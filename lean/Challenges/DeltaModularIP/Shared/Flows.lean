module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.DeltaModularIP.Optimization
public import Challenges.GroupConstrainedIP.Lemmas.PackingData
public import Challenges.DeltaModularIP.Shared.StableSets

/-!
# Cutwidth, binary flows, vertex lengths and ordered partitions
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cutwidth

variable {V E : Type}

/-- Appendix L. At most a words of H can be pairwise edge-disjoint. -/
def WordPackingAtMost [DecidableEq V] (H : SignedGraph V E) (a : ℕ) : Prop :=
  ¬ ∃ W : Fin (a + 1) → Finset E, (∀ i, H.Word (W i)) ∧
    Pairwise fun i j ↦ Disjoint (W i) (W j)

/-- Appendix L. The imbalance (P_H 1)ᵥ is the sum of all end signs at v. -/
def imbalance [Fintype E] [DecidableEq V] (H : SignedGraph V E) (v : V) : ℤ :=
  ∑ e, H.incidence v e

/-- Lemma L.1 (Balancing the ends) and Section 13. The width of a vertex order is the maximum
number of crossing edges over its prefixes. Distinct natural ranks allow gaps after restriction.
The empty prefix has width zero, also the supremum when there are no vertices. -/
def width [Fintype V] [Fintype E] (H : SignedGraph V E) (π : V ↪ ℕ) : ℕ :=
  Finset.univ.sup fun v ↦
    (Finset.univ.filter fun e ↦ ¬ (π (H.left e) ≤ π v ↔ π (H.right e) ≤ π v)).card

/-- Lemma L.2 (Alternating Euler tours). Connectivity ignores edge signs and parallel copies. -/
def underlying (H : SignedGraph V E) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v ↦ ∃ e, H.Joins e u v

/-- Lemma L.2 (Alternating Euler tours). Degree counts all edges incident with v in the loopless
multigraph. -/
def degree [Fintype E] [DecidableEq V] (H : SignedGraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e ↦ H.left e = v ∨ H.right e = v).card

end GroupOptimization.DeltaModularIP.Cutwidth

namespace GroupOptimization.DeltaModularIP.SignedCycles

variable {V E I G : Type} {n m r v : ℕ}

/-- Proposition 13.8 (Binary signed flows with cut certificates). Edges with exactly one end on
shore X. -/
def crosses (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n)) (e : Fin m) :=
  ¬ (H.left e ∈ X ↔ H.right e ∈ X)

end GroupOptimization.DeltaModularIP.SignedCycles

namespace GroupOptimization.DeltaModularIP.SignedFlows

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

variable (H : SignedGraph (Fin n) (Fin m))

/-- Appendix M. The cut E(X,Xᶜ) includes each crossing edge once. -/
def cut (X : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e ↦ SignedCycles.crosses H X e

/-- Section M.1. A binary vector on the edges. -/
abbrev Binary (y : Fin m → ℤ) : Prop := StableBox.Binary y

/-- Section M.1. A feasible point realizes the integral demands b. -/
def Feasible (b : Fin n → ℤ) (y : Fin m → ℤ) : Prop :=
  Binary y ∧ H.incidence *ᵥ y = b

/-- Section M.1. Form P_H^y by negating exactly the columns selected by y. -/
def changedIncidence (y : Fin m → ℤ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun v e ↦ if y e = 1 then -H.incidence v e else H.incidence v e

/-- Section M.1. The cost c^y negates the same entries as the column operation. -/
def changedCost (c y : Fin m → ℤ) : Fin m → ℤ :=
  fun e ↦ if y e = 1 then -c e else c e

/-- Lemma M.3 (Improvement step). Feasibility and minimum cost among all feasible binary points.
-/
def Optimal (b : Fin n → ℤ) (c y : Fin m → ℤ) : Prop :=
  Feasible H b y ∧ ∀ x, Feasible H b x → c ⬝ᵥ y ≤ c ⬝ᵥ x

end GroupOptimization.DeltaModularIP.SignedFlows

namespace GroupOptimization.DeltaModularIP.SignedCycles

/-- Proposition 13.8 (Binary signed flows with cut certificates). A feasible binary flow with
prescribed demand. -/
abbrev BinaryFlow {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)) := SignedFlows.Feasible H

end GroupOptimization.DeltaModularIP.SignedCycles

namespace GroupOptimization.DeltaModularIP.VertexLengths

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

variable {V E G : Type} [AddCommGroup G] {k : ℕ}

/-- Lemma M.5(i) (Multiplicative weights). The vertex lengths y are nonnegative and sum to at most
`budget` (4Π in the lemma). With each occurrence of an arc uv assigned length w(uv)/a₀ + yᵥ, every
simple cycle of nonzero label has total length at least one. -/
def Charges [Fintype V] (Γ : GainMultidigraph V E G) (w : E → ℚ) (a₀ : ℚ)
    (budget : ℕ) (y : V → ℚ) : Prop :=
  Toll.Budget y budget ∧ ∀ C : SimpleCycle Γ, C.gain ≠ 0 →
    1 ≤ (C.arcs.map (Toll.arcLength Γ w a₀ y)).sum

/-- Lemma M.5(ii) (Multiplicative weights). Every occurrence has weight below a₀ and nonzero
label. The vertex bound counts occurrences, including repetitions, and is strict. -/
def CheapCycles (Γ : NetworkOpt.Digraph G n m) (w : Fin m → ℚ) (a₀ : ℚ)
    {r : ℕ} (C : Fin r → SimpleCycle Γ) : Prop :=
  (∀ i, (C i).gain ≠ 0 ∧ ((C i).arcs.map w).sum < a₀) ∧
  ∀ v, (Finset.univ.filter fun i ↦ v ∈ (C i).verts).card < 3 * n

/-- Proposition 13.9 (Vertex lengths or a cheap subgraph that survives deletions) and Lemma M.7
(Certified cheap surviving subgraphs). The number of paths needed per triple. -/
def cTol (g cdl : ℕ) : ℕ := g * cdl + 1

/-- Proposition 13.9 (Vertex lengths or a cheap subgraph that survives deletions) and Lemma M.7
(Certified cheap surviving subgraphs). Starting with P₁ = 1, the step with index j takes P_{j+1}
to P_{j+2}. The separate budget P₀ equals four times P_{cdl+1}. -/
def P (g cdl s : ℕ) : ℕ :=
  let threshold := fun t : ℕ ↦ Nat.rec 1
    (fun j prev ↦ 1 + 3 * (j + 1) * (cdl + 1) * (prev + 2 * cTol g cdl + 1)) (t - 1)
  if s = 0 then 4 * threshold (cdl + 1) else threshold s

/-- Proposition 13.9 (Vertex lengths or a cheap subgraph that survives deletions) and Lemma M.7
(Certified cheap surviving subgraphs). Factor in the weight bound for the subgraph. -/
def F₀ (g cdl : ℕ) : ℕ := 1 + 3 * cTol g cdl * (cdl + 1)

/-- Lemma M.7 (Certified cheap surviving subgraphs). The same set of arcs, paid for once, contains
a cycle of nonzero label avoiding each set of at most cdl deleted vertices. -/
def SurvivingSubgraph (Γ : GainMultidigraph V E G) (w : E → ℝ) (a₀ : ℝ)
    (g cdl : ℕ) : Prop :=
  ∃ S : Finset E, (∑ e ∈ S, w e) ≤ (F₀ g cdl : ℝ) * a₀ ∧
    ∀ X : Finset V, X.card ≤ cdl →
      ∃ C : SimpleCycle Γ, C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ e ∈ C.arcs, e ∈ S

end GroupOptimization.DeltaModularIP.VertexLengths

namespace GroupOptimization.DeltaModularIP.OrderedPartitions

open GainGraphs GroupSFM.Machine
open scoped Classical

variable {n m k : ℕ} {G : Type}

/-- Appendix N. A finite loopless directed multigraph Γ with nonnegative rational lengths. Use
Unit for the labels except in Lemma N.2 (Potentials on a piece). -/
structure Network (G : Type) (n m : ℕ) where
  D : GainMultidigraph (Fin n) (Fin m) G
  loopless : D.toArcEndpoints.Loopless
  ℓ : Fin m → ℚ
  nonneg : ∀ e, 0 ≤ ℓ e

/-- Appendix N. The directed distance is the least length of a walk, or infinity if
there is none. Nonnegative lengths allow a shortest walk with at most n − 1 arcs. -/
def d (Γ : Network G n m) (u v : Fin n) : WithTop ℚ :=
  let lengths := {r : ℚ | ∃ W : Walk Γ.D, W.start = u ∧ W.finish = v ∧
    (W.arcs.map Γ.ℓ).sum = r}
  if h : ∃ r, IsLeast lengths r then ↑h.choose else ⊤

/-- Appendix N. The backward ball B⁻(c,r). -/
def backward (Γ : Network G n m) (c : Fin n) (r : WithTop ℚ) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ d Γ x c ≤ r

/-- Appendix N. The forward ball B⁺(c,r). -/
def forward (Γ : Network G n m) (c : Fin n) (r : WithTop ℚ) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ d Γ c x ≤ r

/-- Appendix N. The arc enters Y from outside. -/
def Enters (Γ : Network G n m) (Y : Finset (Fin n)) (e : Fin m) : Prop :=
  Γ.D.tail e ∉ Y ∧ Γ.D.head e ∈ Y

/-- Appendix N. An occurrence crosses Y if it enters or leaves Y. -/
def Crosses (Γ : Network G n m) (Y : Finset (Fin n)) (e : Fin m) : Prop :=
  Enters Γ Y e ∨ (Γ.D.tail e ∈ Y ∧ Γ.D.head e ∉ Y)

/-- Appendix N. A center c of a nonempty piece Q can lie outside Q. Both distances
are measured in the whole graph. -/
def Center (Γ : Network G n m) (Q : Finset (Fin n)) (c : Fin n) : Prop :=
  Q.Nonempty ∧ ∀ x ∈ Q, d Γ c x ≤ ↑(1/4 : ℚ) ∧ d Γ x c ≤ ↑(1/4 : ℚ)

/-- Section N.1. The number of cuts allowed per segment, with cC a positive integer. -/
def cR (cC : ℕ+) : ℕ := 12 + Nat.clog 2 cC

/-- Section N.4. The hidden list consists of at most cC simple paths or simple cycles of
total length at most cC. A path may have no arcs. -/
def ShortList (Γ : Network Unit n m) (cC : ℕ+) (walks : List (Walk Γ.D)) : Prop :=
  walks.length ≤ (cC : ℕ) ∧ ((walks.flatMap Walk.arcs).map Γ.ℓ).sum ≤ (cC : ℕ) ∧
    ∀ W ∈ walks, W.verts.Nodup ∨
      (W.finish = W.start ∧ W.arcs ≠ [] ∧ (W.arcs.map Γ.D.tail).Nodup)

/-- Section N.4. Count all crossing occurrences in either direction with multiplicity. -/
def crossings (Γ : Network Unit n m) (arcs : List (Fin m)) (S : Finset (Fin n)) : ℕ :=
  (arcs.filter fun e ↦ decide (Crosses Γ S e)).length

end GroupOptimization.DeltaModularIP.OrderedPartitions

namespace GroupOptimization.DeltaModularIP.SignedCycles

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical

variable {V E I G : Type} {n m r v : ℕ}

/-- Lemma 13.10 (Ordered partitions). Stages have their own indices even when carrying equal sets.
Each transition has its own center and potential. -/
structure Stages (n : ℕ) (G : Type) where
  size : ℕ
  count : ℕ
  X : Fin size → Finset (Fin n)
  start : Fin size
  finish : Fin size
  src : Fin count → Fin size
  dst : Fin count → Fin size
  center : Fin count → Fin n
  φ : Fin count → Fin n → G

/-- Lemma 13.10 (Ordered partitions). Output all stages and transitions. Potential values outside
the emitted piece are immaterial. -/
def Stages.output {l : ℕ} (number : Fin l ≃ G) (D : Stages n G) : Value :=
  .pair (.endpoints (D.start, D.finish)) (.pair (.vec D.size fun i ↦ .mask (D.X i))
    (.vec D.count fun a ↦ .pair (.endpoints (D.src a, D.dst a))
      (.pair (.idx (D.center a).val) (.vec n fun u ↦ .groupIndex number (D.φ a u)))))

/-- Lemma 13.10 (Ordered partitions). A distance at most one quarter is witnessed in the whole
graph. -/
def Near (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : Fin m → ℚ) (u v : Fin n) : Prop :=
  ∃ W : Walk Γ, W.start = u ∧ W.finish = v ∧ (W.arcs.map w).sum ≤ 1 / 4

/-- Lemma 13.10 (Ordered partitions). Strict decrease makes the stage graph acyclic. The center
can lie outside the piece, and only short internal arcs need a potential. -/
def Stages.Valid [AddCommGroup G] (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : Fin m → ℚ)
    (D : Stages n G) : Prop :=
  D.X D.start = Finset.univ ∧ D.X D.finish = ∅ ∧ ∀ a,
    D.X (D.dst a) ⊂ D.X (D.src a) ∧
    let Q := D.X (D.src a) \ D.X (D.dst a)
    (∀ u ∈ Q, Near Γ w (D.center a) u ∧ Near Γ w u (D.center a)) ∧
    ((∀ C : SimpleCycle Γ, C.gain ≠ 0 → 1 ≤ (C.arcs.map w).sum) →
      ∀ e, Γ.tail e ∈ Q → Γ.head e ∈ Q → w e < 1 / 4 →
        D.φ a (Γ.head e) - D.φ a (Γ.tail e) = Γ.gain e)

/-- Lemma 13.10 (Ordered partitions). Count crossings of a prefix by testing its complement X. The
list keeps multiplicity and counts both directions together. -/
def Stages.Orders (Γ : GainMultidigraph (Fin n) (Fin m) G) (w : Fin m → ℚ)
    (D : Stages n G) (c : ℕ) : Prop :=
  ∀ L : List (ArcPath Γ ⊕ SimpleCycle Γ), L.length ≤ c →
    let arcs := L.flatMap (Sum.elim (fun P ↦ P.arcs) (fun C ↦ C.arcs))
    (arcs.map w).sum ≤ c →
    let good := fun i ↦ arcs.countP (fun e ↦
      decide (¬ (Γ.tail e ∈ D.X i ↔ Γ.head e ∈ D.X i))) ≤
        20000 * c ^ 2 * (12 + Nat.clog 2 c)
    Relation.ReflTransGen (fun i j ↦ good i ∧ good j ∧
      ∃ a, D.src a = i ∧ D.dst a = j) D.start D.finish

end GroupOptimization.DeltaModularIP.SignedCycles
