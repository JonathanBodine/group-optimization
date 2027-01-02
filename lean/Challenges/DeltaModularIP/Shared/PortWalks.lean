module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.GroupConstrainedIP.GainGraphs

/-!
# Signed double covers, port lists, selections and walks
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.SignedCycles

open GainGraphs

variable {V E I G : Type} {n m r v : ℕ}

/-- Section 11.1. Both arcs in the double cover carry the original edge label.
A true bit traverses the edge from left to right. -/
def cover (H : SignedGraph V E) (γ : E → G) : GainMultidigraph (V × ℤˣ) (E × Bool) G where
  tail a := if a.2 then (H.left a.1, H.ε a.1) else (H.right a.1, H.ε' a.1)
  head a := if a.2 then (H.right a.1, -H.ε' a.1) else (H.left a.1, -H.ε a.1)
  gain a := γ a.1

end GroupOptimization.DeltaModularIP.SignedCycles

namespace GroupOptimization.DeltaModularIP.SignedCycles

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical

variable {V E I G : Type} {n m r v : ℕ}

/-- Section 13.2. Port occurrences are indexed by I. A true bit means list A,
a false bit means list B. -/
structure PortLists (V I G : Type) where
  vertex : I → V
  sign : I → ℤˣ
  label : I → G
  listA : I → Bool

/-- Theorem 13.3 (Cut theorem for signed graphs). The labels of binary selections with zero signed
end sum and equal counts at most 2(|G|−1) on the two lists. -/
def selections [DecidableEq V] [AddCommGroup G] [Fintype G] (H : SignedGraph V E)
    (γ : E → G) (P : PortLists V I G) : Set G :=
  {g | ∃ (F : Finset E) (S : Finset I),
    (∀ u, (∑ e ∈ F, H.incidence u e) +
      (∑ i ∈ S, if P.vertex i = u then (P.sign i : ℤ) else 0) = 0) ∧
    (S.filter fun i ↦ P.listA i).card = (S.filter fun i ↦ ¬ P.listA i).card ∧
    (S.filter fun i ↦ P.listA i).card ≤ 2 * (Fintype.card G - 1) ∧
    g = (∑ e ∈ F, γ e) + ∑ i ∈ S, P.label i}

/-- Theorem 13.3 (Cut theorem for signed graphs). A port walk has opposite signs at every turn,
including the two turns at the ports. An empty intervening walk is allowed. -/
structure PortWalk (H : SignedGraph V E) (γ : E → G) (P : PortLists V I G) where
  first : I
  last : I
  walk : Walk (cover H γ)
  start : walk.start = (P.vertex first, -P.sign first)
  finish : walk.finish = (P.vertex last, P.sign last)

/-- Theorem 13.3 (Cut theorem for signed graphs). Balanced collections count both port occurrences
per walk. The labels count repetitions of ports, edges and entire walks. -/
def BalancedCollections [AddCommGroup G] (H : SignedGraph V E) (γ : E → G)
    (P : PortLists V I G) (X : Finset V) (K : AddSubgroup G) : Prop :=
  ∀ L : List (PortWalk H γ P), (∀ W ∈ L, ∀ s ∈ W.walk.verts, s.1 ∉ X) →
    let ports := L.flatMap fun W ↦ [W.first, W.last]
    ports.countP P.listA = ports.countP (fun i ↦ !P.listA i) →
    (L.map fun W ↦ P.label W.first + W.walk.gain + P.label W.last).sum ∈ K

end GroupOptimization.DeltaModularIP.SignedCycles

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## I.1. Nodes, links and the walk digraph -/

/-- Section I.1. The objects are edges and individual ports. -/
abbrev Object (E R : Type) := E ⊕ R

/-- Section I.1. A loopless signed graph with ports indexed by R. The two lists
are distinguished by membership in A. Their internal order plays no role.
The ordering of the ends orients each edge baseline, and the first end label
fixes the split of the edge label. -/
structure PortGraph (V E R G : Type) extends SignedGraph V E where
  loopless : ∀ e, left e ≠ right e
  portAt : R → V
  portSign : R → ℤˣ
  A : Set R
  γ : Object E R → G
  firstLabel : E → G

/-- Section I.1. The two nodes of each object, ordered from false to true
along its baseline. For a port these are its end and its leaf. -/
abbrev Node (E R : Type) := Object E R × Bool

/-- Section I.1. The other node of the object. -/
def mate (x : Node E R) : Node E R := (x.1, !x.2)

/-- Section I.1. The leaf of port f. -/
def leaf (f : R) : Node E R := (.inr f, true)

/-- Section I.1. An end is a node other than a leaf. -/
def IsEnd (x : Node E R) : Prop := x ∉ Set.range leaf

namespace PortGraph

variable (H : PortGraph V E R G)

/-- Section I.1. The second list consists of the remaining ports. -/
def B : Set R := H.Aᶜ

/-- Section I.1. Vertex of an end. The value at a leaf is never used as an end. -/
def vertex : Node E R → V
  | (.inl e, false) => H.left e
  | (.inl e, true) => H.right e
  | (.inr f, _) => H.portAt f

/-- Section I.1. End sign, read only at ends. -/
def sign : Node E R → ℤˣ
  | (.inl e, false) => H.ε e
  | (.inl e, true) => H.ε' e
  | (.inr f, _) => H.portSign f

/-- Section I.1. A binary selection has signed end sum zero at each vertex. -/
def Selection (D : Finset (Object E R)) : Prop :=
  ∀ v, ∑ o ∈ D, ∑ b : Bool,
    (if IsEnd (o, b) ∧ H.vertex (o, b) = v then (H.sign (o, b) : ℤ) else 0) = 0

/-- Section I.1. Objects removed with a set X of vertices. -/
def atVertices (X : Set V) : Set (Object E R) :=
  {o | ∃ b, IsEnd (o, b) ∧ H.vertex (o, b) ∈ X}

/-- Section I.1. A turn joins opposite ends at one vertex, in either direction. -/
def Turn (x y : Node E R) : Prop :=
  IsEnd x ∧ IsEnd y ∧ H.vertex x = H.vertex y ∧ H.sign x = -H.sign y

/-- Section I.1. Store x₀, …, xℓ and the final leaf. In each consecutive
pair x, z the next entry is y* for the turn x, y. Thus the intermediate
objects are edges. Repeated objects, including the two ports, are allowed. -/
def PortWalk (w : List (Node E R)) : Prop :=
  (∃ f, w.head? = some (mate (leaf f))) ∧ (∃ f, w.getLast? = some (leaf f)) ∧
    w.IsChain (fun x z ↦ H.Turn x (mate z))

/-- Section I.1. Port walks of H − O, retaining the original object names. -/
def Survives (O : Set (Object E R)) (w : List (Node E R)) : Prop :=
  H.PortWalk w ∧ ∀ x ∈ w, x.1 ∉ O

/-- Section I.1. A transition is oriented from the positive end to the negative one. -/
def Transition (x y : Node E R) : Prop := H.Turn x y ∧ H.sign x = 1

/-- Section I.1. Oriented baselines and transitions. -/
def IsLink (x y : Node E R) : Prop :=
  (x.2 = false ∧ y = mate x) ∨ H.Transition x y

/-- Section I.1. The link set 𝒜. The two projections of a link give its ordered nodes. -/
abbrev Link := {a : Node E R × Node E R // H.IsLink a.1 a.2}

/-- Section I.1. End labels add to the object label and leaf labels are zero. -/
def nodeLabel [AddCommGroup G] : Node E R → G
  | (.inl e, false) => H.firstLabel e
  | (.inl e, true) => H.γ (.inl e) - H.firstLabel e
  | (.inr f, false) => H.γ (.inr f)
  | (.inr _, true) => 0

/-- Section I.1. Transition labels are sums of end labels, baseline labels vanish. -/
def linkLabel [AddCommGroup G] (a : H.Link) : G :=
  if H.Transition a.val.1 a.val.2 then H.nodeLabel a.val.1 + H.nodeLabel a.val.2 else 0

end PortGraph

namespace PortGraph

variable (H : PortGraph V E R G) [AddCommGroup G]

variable [Fintype E] [Fintype R]

/-- Lemma I.7. The ports of a selection. -/
def ports (D : Finset (Object E R)) : Set R := {f | Sum.inr f ∈ D}

/-- Lemma I.8. The missing label hypothesis, with the bound on each list separately. -/
def Missing [Fintype G] (ρ : G) : Prop :=
  ∀ D, H.Selection D → (ports D ∩ H.A).ncard = (ports D ∩ H.B).ncard →
    (ports D ∩ H.A).ncard ≤ 2 * (Fintype.card G - 1) → ∑ o ∈ D, H.γ o ≠ ρ

/-- Proposition I.14. Balanced collection in H − O. In the concatenated node
lists each port occurrence contributes once, including repeated occurrences. -/
def Balanced (O : Set (Object E R)) (C : List (List (Node E R))) : Prop :=
  (∀ w ∈ C, H.Survives O w) ∧
    (C.flatten.map fun x ↦ match x.1 with
      | .inl _ => (0 : ℤ)
      | .inr f => if f ∈ H.A then 1 else -1).sum = 0

end PortGraph

end GroupOptimization.DeltaModularIP.Cut
