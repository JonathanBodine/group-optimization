module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.GroupConstrainedIP.Lemmas.PackingData
public import Challenges.DeltaModularIP.Shared.DirectedPaths
public import Challenges.DeltaModularIP.Shared.PortWalks
public import Challenges.DeltaModularIP.Shared.Words

/-!
# Appendix K. Labels of words after bounded deletion

The states of the double cover retain their signs. An arc also remembers its edge of H,
so a walk chooses a particular arc even when several have the same ends. We record a
strong component by its states, with all arcs of the ambient graph between them.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E G : Type} {H : SignedGraph V E} {a b n k : ℕ}

/-! ## K.1. Conventions

See `Challenges.DeltaModularIP.Shared.Words` for paths, linkages, congestion, fences and mate
orbits. Linkage paths share no state. Paths disjoint over H share no underlying vertex.
-/

export SignedCycles (Loopless State)

variable {Ψ : Subgraph H}

/-! ## K.2. Linking marks and counting losses -/

/-- Hypothesis (M). A mark outside X is good when both its states communicate with
every state of Ω_X in Γ_H − X. Only the states of the given subgraph matter. -/
def Good (H : SignedGraph V E) (X : Finset V) (ΩX : Set (State V)) (v : V) : Prop :=
  v ∉ X ∧ ∀ ε : ℤˣ, ∀ y ∈ ΩX, Communicate (delete H X) (v, ε) y

/-- Sections K.2–K.7. The standing graph assumptions and (M). Exactly the d vertices
of A are marked, all on M. For each deletion of fewer than d vertices, Ω_X is nonempty
and at least d − |X| marks are good for X. -/
structure MarkedPath (H : SignedGraph V E) (q d : ℕ) (A : Finset V)
    (Ω : Finset V → Set (State V)) (M : Path (cover H)) : Prop where
  loopless : Loopless H
  packing : H.PackingAtMost q
  free : MateFree M.states
  size : A.card = d
  marked : (A : Set V) ⊆ M.vertices
  afterDeletion : ∀ X : Finset V, X.card < d →
    (Ω X).Nonempty ∧ Ω X ⊆ (delete H X).states ∧
      d - X.card ≤ (A.filter (Good H X (Ω X))).card

/-- Lemma K.2. One state over each of m distinct marks. -/
def OverMarks (A : Finset V) (S : Set (State V)) (m : ℕ) : Prop :=
  MateFree S ∧ S.ncard = m ∧ ∀ x ∈ S, x.1 ∈ A

/-- Lemmas K.3 and K.8. Count columns hit by X or failing communication at either end. -/
def losses (F : Fence (cover H) a b) (X : Finset V) (ΩX : Set (State V)) : ℕ :=
  let survives := fun j ↦ Disjoint (F.col j).vertices (X : Set V) ∧
    ∀ x ∈ ΩX, Communicate (delete H X) (F.col j).first x ∧
      Communicate (delete H X) (F.col j).last x
  {j | ¬ survives j}.ncard

/-! ## K.3. Rounding to mate-free paths -/

/-- Lemmas K.4–K.6. A mate-free path in Ψ from S to S*. -/
def Representative (P : Path Ψ) (S : Set (State V)) : Prop :=
  MateFree P.states ∧ P.first ∈ S ∧ P.last ∈ mates S

/-! ## Lemma H.3 (§H.2). Explicit sizes used in Lemma K.5 (§K.4) -/

/-- Lemma H.3. The number k_s of longitudinal paths Πⱼ, with d = (s + 1)². -/
def fenceK (s : ℕ) :=
  let d := (s + 1)^2
  let J := d * (2 * d + 1)
  1 + d * (J + 1)^d

/-- Lemma H.3. The number w_s of traversals Cᵢ, each meeting every Πⱼ. -/
def fenceW (s : ℕ) :=
  let d := (s + 1)^2
  d * d^2 * 2^(fenceK s * (fenceK s - 1))

/-! ## K.4. Dense contacts -/

/-- Lemma K.5. The common fence size s₀. -/
def s₀ (b₀ r₀ : ℕ) := max (max b₀ r₀) 2

/-- Lemma K.5. A lower bound on the pool size at the end of the extraction. -/
def h (s : ℕ) := max (max 2 (fenceK s)) (fenceW s + 2 * s)

/-- Lemma K.5. The number z of sampled horizontals. -/
def z (s : ℕ) := 2 * fenceK s * (h s).factorial + fenceW s

/-- Lemma K.5. The threshold c_d(n,η) for the number of dense references. -/
def cDense (s n : ℕ) (η : ℝ) : ℕ :=
  let m₁ := (h s)^(2^(z s))
  let m₂ := m₁ * (z s + 1) * (m₁ * z s * 3^(z s))^(z s)
  let m₀ := m₁ + z s + 2 * n * m₂ + 1
  5 * n + 4 * ⌈(m₀ : ℝ) * (8 / η)^(z s)⌉₊

/-- Section K.4. References are mate-free, pairwise disjoint over H, and come with
heads and tails of congestion at most four. -/
def References (A : Finset V) (R : Fin k → Path Ψ) : Prop :=
  (∀ i, MateFree (R i).states) ∧
    (Pairwise fun i j ↦ DisjointOver (R i).states (R j).states) ∧ Anchored A R 4

/-- Section K.4. The arc xy of e lies on a reference or on its mate traversal. -/
def OnTraversal (R : Fin k → Path Ψ) (e : E) (x y : State V) : Prop :=
  ∃ i, (R i).Uses e x y ∨ (R i).Uses e (mate y) (mate x)

/-- Section K.4. Traversals cost zero and all other arcs cost one. -/
def weight (R : Fin k → Path Ψ) (e : E) (x y : State V) : ℕ :=
  if OnTraversal R e x y then 0 else 1

/-- Section K.4. The total weight sums over the arcs on all n paths. -/
def totalWeight (R : Fin k → Path Ψ) (P : Fin n → Path Ψ) : ℕ :=
  ∑ i, ∑ j : Fin (P i).length,
    weight R ((P i).edge j) ((P i).vertex j.castSucc) ((P i).vertex j.succ)

/-- Section K.4. A lightest S-to-S* linkage minimizes total weight at the same order n. -/
def Lightest (R : Fin k → Path Ψ) (S : Set (State V)) (P : Fin n → Path Ψ) : Prop :=
  Linkage P S (mates S) ∧
    ∀ Q : Fin n → Path Ψ, Linkage Q S (mates S) → totalWeight R P ≤ totalWeight R Q

/-- Section K.4. A reference is dense if it meets at least ηn paths over H. -/
def Dense (P : Fin n → Path Ψ) (η : ℝ) (R : Path Ψ) : Prop :=
  η * n ≤ ({i | ¬ DisjointOver (P i).states R.states}.ncard : ℝ)

/-- Lemma K.5. The standing marked path and the data of the dense contact hypothesis.
R indexes the k references and P the n paths in the lightest linkage. -/
structure DenseContacts (H : SignedGraph V E) (q d b₀ r₀ n k : ℕ) (η : ℝ) where
  A : Finset V
  Ω : Finset V → Set (State V)
  M : Path (cover H)
  marked : MarkedPath H q d A Ω M
  dimensions : 2 ≤ b₀ ∧ 2 ≤ r₀
  density : 0 < η ∧ η ≤ 1
  order : 8 * (z (s₀ b₀ r₀) : ℝ) / η ≤ n
  Ψ : Subgraph H
  closed : Ψ.MateClosed
  S : Set (State V)
  terminals : S ⊆ Ψ.states ∧ MateFree S
  R : Fin k → Path Ψ
  references : References A R
  P : Fin n → Path Ψ
  lightest : Lightest R S P
  many : cDense (s₀ b₀ r₀) n η < {i | Dense P η (R i)}.ncard

/-! ### The split network in the proof of Lemma K.5 -/

/-- Lemma K.5. Besides the source and sink, each state contributes x⁻ and x⁺. -/
inductive Node (V : Type)
  | source
  | sink
  | minus (x : State V)
  | plus (x : State V)

/-- Lemma K.5. The involution φ exchanges source with sink and x⁻ with (x*)⁺. -/
def Node.φ : Node V → Node V
  | .source => .sink
  | .sink => .source
  | .minus x => .plus (mate x)
  | .plus x => .minus (mate x)

/-- Lemma K.5. The four kinds of network arcs, before restriction to Ψ and S. -/
inductive Arc (V E : Type)
  | split (x : State V)
  | step (e : E) (x y : State V)
  | enter (x : State V)
  | exit (x : State V)

namespace Arc

/-- Lemma K.5. The arcs present in the split network. -/
def Valid (Ψ : Subgraph H) (S : Set (State V)) : Arc V E → Prop
  | .split x => x ∈ Ψ.states
  | .step e x y => Ψ.arc e x y
  | .enter x => x ∈ S
  | .exit x => x ∈ mates S

/-- Lemma K.5. Initial node of a network arc. -/
def tail : Arc V E → Node V
  | .split x => .minus x
  | .step _ x _ | .exit x => .plus x
  | .enter _ => .source

/-- Lemma K.5. Final node of a network arc. -/
def head : Arc V E → Node V
  | .split x => .plus x
  | .step _ _ y | .enter y => .minus y
  | .exit _ => .sink

/-- Lemma K.5. The reversed arc between the images under φ. -/
def φ : Arc V E → Arc V E
  | .split x => .split (mate x)
  | .step e x y => .step e (mate y) (mate x)
  | .enter x => .exit (mate x)
  | .exit x => .enter (mate x)

/-- Lemma K.5. Only arcs coming from Ψ have capacity larger than one. -/
def capacity (n : ℕ) : Arc V E → ℝ
  | .step .. => 2 * (n : ℝ) + 1
  | _ => 1

/-- Lemma K.5. Only steps along arcs of Ψ can have positive weight. -/
def cost (R : Fin k → Path Ψ) : Arc V E → ℝ
  | .step e x y => weight R e x y
  | _ => 0

/-- Lemma K.5. Read a linkage path from source to sink through the split states. -/
def On (P : Path Ψ) : Arc V E → Prop
  | .split x => x ∈ P.states
  | .step e x y => P.Uses e x y
  | .enter x => x = P.first
  | .exit x => x = P.last

end Arc

/-- Lemma K.5. The average of the flow carried by P and its image under φ. -/
def averageFlow (P : Fin n → Path Ψ) (e : Arc V E) : ℝ :=
  let f := fun a : Arc V E ↦ ({i | a.On (P i)}.ncard : ℝ)
  (f e + f e.φ) / 2

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-- Lemma K.5. The residual arc ξζ has weight c, with reverse arcs of negated weight
on positive flow and forward arcs on unused capacity. -/
def Residual (D : DenseContacts H q d b₀ r₀ n k η) (ξ ζ : Node V) (c : ℝ) : Prop :=
  ∃ e : Arc V E, e.Valid D.Ψ D.S ∧
    ((averageFlow D.P e < e.capacity n ∧ ξ = e.tail ∧ ζ = e.head ∧ c = e.cost D.R) ∨
     (0 < averageFlow D.P e ∧ ξ = e.head ∧ ζ = e.tail ∧ c = -e.cost D.R))

/-- Lemma K.5. θ(ξ) is the least weight of a residual path ending at ξ, allowing
the trivial path. The edge entries of W record the chosen residual arc weights. -/
def LeastWeights (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ) : Prop :=
  ∀ ξ : Node V, (ξ = .source ∨ ξ = .sink ∨ ∃ x ∈ D.Ψ.states, ξ = .minus x ∨ ξ = .plus x) →
    IsLeast {c | ∃ W : Walk (Node V) ℝ, W.last = ξ ∧ Function.Injective W.vertex ∧
      (∀ i : Fin W.length, Residual D (W.vertex i.castSucc) (W.vertex i.succ) (W.edge i)) ∧
      c = ∑ i, W.edge i} (θ ξ)

/-- Lemma K.5. The antisymmetrized potential θ̄. -/
def θbar (θ : Node V → ℝ) (ξ : Node V) := (θ ξ - θ ξ.φ) / 2

/-- Lemma K.5. The first time t⁻(x) at a state. -/
def tMinus (θ : Node V → ℝ) (x : State V) := θbar θ (.minus x)

/-- Lemma K.5. The second time t⁺(x) at a state. -/
def tPlus (θ : Node V → ℝ) (x : State V) := θbar θ (.plus x)

/-- Equation (K.2). States of Ψ whose half-open time interval contains α. -/
def Y (Ψ : Subgraph H) (θ : Node V → ℝ) (α : ℝ) :=
  {x ∈ Ψ.states | tMinus θ x ≤ α ∧ α < tPlus θ x}

/-- Equation (K.2). States of Ψ crossing α with the other endpoint convention. -/
def Y' (Ψ : Subgraph H) (θ : Node V → ℝ) (α : ℝ) :=
  {x ∈ Ψ.states | tMinus θ x < α ∧ α ≤ tPlus θ x}

/-! ## K.5. Simultaneous representatives -/

/-- Section K.5, hypothesis (F). No mate-free subgraph admits the specified fence
with an anchoring of congestion at most ten. -/
def NoFence (H : SignedGraph V E) (A : Finset V) (r₀ b₀ : ℕ) : Prop :=
  ¬ HasAnchoredFence (cover H) A r₀ b₀ 10

/-- Section K.5. The required linkage order u_j for j ≥ 1. The recursion starts at
u₁ = q + 2 and sets n_j using u_{j−1}. Index zero is unused. -/
def u (q s : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => q + 2
  | j + 2 =>
    let n := max (2 * u q s (j + 1)) (16 * z s)
    max n (q + 2 * ((j + 1) * cDense s n (1 / 2) + 1))

/-- Lemma K.6. Every state of S has a head from a mark. Congestion is bounded for
this set of heads alone. -/
def HasHeads [Fintype V] (H : SignedGraph V E) (A : Finset V) (S : Set (State V)) : Prop :=
  ∃ heads : S → Path (cover H),
    (∀ x, (heads x).first.1 ∈ A ∧ (heads x).last = x.val) ∧ CongestionAtMost heads 4

/-! ## K.8. Mate orbits of strong components -/

/-- Section K.8. Minimum deletion size for 𝓢 = 𝓗. Deleting all vertices gives 𝓢 = 𝓗 = {0}. -/
def cost [Fintype V] [AddCommGroup G] (H : SignedGraph V E) (γ : E → G) : ℕ :=
  sInf {m | ∃ X : Finset V, X.card = m ∧
    𝓢 H γ (surviving H X) = (𝓗 H γ (surviving H X) : Set G)}

/-- Lemma K.10. Restrict the edge type to D, keeping the vertices and both end signs. -/
def restrictEdges (H : SignedGraph V E) (D : Set E) : SignedGraph V D where
  left e := H.left e.val
  right e := H.right e.val
  ε e := H.ε e.val
  ε' e := H.ε' e.val

/-! ## K.9. The finite bounds in the proof of Theorem 13.4(i) -/

/-- Section K.9. Membership in 𝓚(G,q,𝓢₀) for a signed graph with labels γ. -/
def InClass [AddCommGroup G] (H : SignedGraph V E) (γ : E → G) (q : ℕ) (𝓢₀ : Set G) : Prop :=
  Loopless H ∧ H.PackingAtMost q ∧ 𝓢 H γ Set.univ = 𝓢₀

/-- Section K.9. The number c bounds the cost throughout the given class. -/
def ClassBound [AddCommGroup G] (q : ℕ) (𝓢₀ : Set G) (c : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (H : SignedGraph V E) (γ : E → G),
    InClass H γ q 𝓢₀ → cost H γ ≤ c

/-- Section K.9. The common bound c_* covers smaller label sets, one fewer unbalanced
cycle, proper subgroups and quotients by a nonzero element. In the minimality argument
each of these finitely many classes has a smaller triple (|G|, q, |𝓢₀|), so one can
take the maximum of their bounds. -/
def SmallerClassBounds [AddCommGroup G] (q : ℕ) (𝓢₀ : Set G) (c : ℕ) : Prop :=
  (∀ S ⊂ 𝓢₀, 0 ∈ S → ClassBound q S c) ∧
  (1 ≤ q → ∀ S ⊆ 𝓢₀, 0 ∈ S → ClassBound (q - 1) S c) ∧
  (∀ G₀ : AddSubgroup G, G₀ ≠ ⊤ → ∀ S : Set G₀, 0 ∈ S → ClassBound q S c) ∧
  (∀ y : G, y ≠ 0 → ∀ S : Set (G ⧸ AddSubgroup.zmultiples y), 0 ∈ S → ClassBound q S c)

/-- Section K.9 (a)–(d). Given the smaller-class bounds and F ≥ c_*, the chosen graph
has cost greater than F + (q + |G|)c_*. Positive cost forces 𝓢₀ ≠ G since 𝓢(H) ⊆ 𝓗(H).
As 0 ∈ 𝓢(H), this also gives |G| ≥ 2. -/
structure LargeCost [Fintype V] [AddCommGroup G] [Fintype G] (H : SignedGraph V E) (γ : E → G)
    (q : ℕ) (𝓢₀ : Set G) (cStar F : ℕ) : Prop where
  bounds : SmallerClassBounds q 𝓢₀ cStar
  budget : cStar ≤ F
  member : InClass H γ q 𝓢₀
  large : F + (q + Fintype.card G) * cStar < cost H γ

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]
variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

/-- Lemma K.1 (Signs along the double cover). Projection gives the product of the
endpoint signs. A negative closed walk contains an unbalanced cycle, and a mate-free
directed cycle projects to a cycle whose edge set is a word of the same label. -/
theorem signsAlongTheDoubleCover (H : SignedGraph V E) (hH : Loopless H)
    (hq : H.PackingAtMost q) (γ : E → G) :
    (∀ W : Walk (State V) E, W.InCover (cover H) →
      W.project.InGraph H ∧ W.project.first = W.first.1 ∧ W.project.last = W.last.1 ∧
        W.project.sign H = W.first.2 * W.last.2) ∧
    (∀ W : Walk V E, W.InGraph H → W.first = W.last → W.sign H = -1 →
      ∃ C : H.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ Set.range W.vertex ∧
        Set.range C.edge ⊆ Set.range W.edge) ∧
    ∀ C : DirectedCycle H, MateFree C.states → C.ProjectsToWord γ := by
  sorry

/-- Lemma K.2 (Linking marks). Under (M), let m ≤ d. Any two sets each choosing one
state over each of m distinct marks admit a linkage of order m in the double cover. -/
theorem linkingMarks (hM : MarkedPath H q d A Ω M) (m : ℕ) (hm : m ≤ d)
    (S T : Set (State V)) (hS : OverMarks A S m) (hT : OverMarks A T m) :
    ∃ P : Fin m → Path (cover H), Linkage P S T := by
  sorry

/-- Lemma K.3 (Losses after deletion). Under (M), let the columns be disjoint over H
with anchoring congestion at most ten. For |X| < d, all but at most 41|X| columns
survive deletion of X and communicate at both ends with every state of Ω_X. -/
theorem lossesAfterDeletion (hM : MarkedPath H q d A Ω M) (F : Fence (cover H) a b)
    (hcols : Pairwise fun i j ↦ DisjointOver (F.col i).states (F.col j).states)
    (hheads : Anchored A F.col 10) (X : Finset V) (hX : X.card < d) :
    losses F X (Ω X) ≤ 41 * X.card := by
  sorry

/-- Lemma K.4 (Rounding). With the standing assumptions through Section K.7, round
a linkage in a mate-closed subgraph to at least (n − q)/2 mate-free paths disjoint
over H. The inequality counts paths without rounding down half-integers. -/
theorem rounding (hM : MarkedPath H q d A Ω M) (Ψ : Subgraph H) (hΨ : Ψ.MateClosed)
    (S : Set (State V)) (hS : S ⊆ Ψ.states) (hfree : MateFree S)
    (hlink : ∃ P : Fin n → Path Ψ, Linkage P S (mates S)) :
    ∃ (m : ℕ) (T : Fin m → Path Ψ), n ≤ 2 * m + q ∧
      (∀ i, Representative (T i) S) ∧
      Pairwise fun i j ↦ DisjointOver (T i).states (T j).states := by
  sorry

open FenceClosure FenceTraversals in
/-- Lemma H.3. The union of w_s ordered traversals and the contact hulls of k_s longitudinal paths
contains an (s,s)-fence. Each column runs from a hull's start to a possibly different hull's end. -/
theorem fenceFromOrderedTraversalsExplicit.{u} (s : ℕ) (hs : 2 ≤ s) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
      («Π» : DirectedPaths.Linkage Γ (fenceK s)) (C : DirectedPaths.Linkage Γ (fenceW s)),
      OrderedTraversals «Π» C →
      ∃ «Π₀» : DirectedPaths.Linkage Γ (fenceK s), IsContactHullFamily «Π» C «Π₀» ∧
        ∃ F : AlternatingFence Γ (2 * s) s,
          F.arcGraph ≤ «Π₀».arcGraph ⊔ C.arcGraph ∧
          (∀ x, F.UsesVertex x → «Π₀».UsesVertex x ∨ C.UsesVertex x) ∧
          F.cols.starts ⊆ «Π₀».starts ∧ F.cols.ends ⊆ «Π₀».ends := by
  sorry

/-- Lemma K.5 (Anchored fence from dense contacts). If more than c_d(n,η) references
are dense for the lightest linkage, a mate-free subgraph of Ψ contains the prescribed
fence with anchoring congestion at most six. -/
theorem anchoredFenceFromDenseContacts (D : DenseContacts H q d b₀ r₀ n k η) :
    HasAnchoredFence D.Ψ D.A r₀ b₀ 6 := by
  sorry

omit [Fintype V] in
/-- Equation (K.1) (Antisymmetry of the times). For every potential θ and state x,
the involution exchanges x⁺ and (x*)⁻, so antisymmetrization gives t⁻(x*) = −t⁺(x). -/
theorem timeAntisymmetry (θ : Node V → ℝ) :
    ∀ x : State V, tMinus θ (mate x) = -tPlus θ x := by
  sorry

/-- (T1) (Monotonicity along the linkage). In the proof of Lemma K.5 with least
residual weights θ, θ̄ increases by at least the weight of each arc from source to
sink along a linkage path. In particular t⁻ ≤ t⁺ on those paths. -/
theorem timesAlongLinkage (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) :
    (∀ i, ∀ e : Arc V E, e.On (D.P i) → θbar θ e.tail + e.cost D.R ≤ θbar θ e.head) ∧
      ∀ i, ∀ x ∈ (D.P i).states, tMinus θ x ≤ tPlus θ x := by
  sorry

/-- (T2) (Times on reference arcs). Under the assumptions of Lemma K.5 with least
residual weights θ, each traversal arc xy of a reference has t⁻(y) ≤ t⁺(x). -/
theorem timesOnReferences (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) :
    ∀ e x y, OnTraversal D.R e x y → tMinus θ y ≤ tPlus θ x := by
  sorry

/-- (T3) (Strict time jumps). Under the assumptions of Lemma K.5 with least residual
weights θ, a strict jump saturates the split arc and the state lies on the linkage. -/
theorem strictTimeJumps (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) :
    ∀ x ∈ D.Ψ.states, tMinus θ x < tPlus θ x →
      averageFlow D.P (.split x) = 1 ∧ ∃ i, x ∈ (D.P i).states := by
  sorry

/-- Equation (K.2) (States crossing a level). Under the assumptions of Lemma K.5
with least residual weights θ, at most n states cross a real level for either
choice of the closed endpoint. -/
theorem statesCrossingLevel (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) (α : ℝ) :
    (Y D.Ψ θ α).ncard ≤ n ∧ (Y' D.Ψ θ α).ncard ≤ n := by
  sorry

/-- (T4) (Separation of contacts). Under the assumptions of Lemma K.5 with least
residual weights θ, two contacts in path order with distinct references have
a time gap of at least one. -/
theorem separationOfContacts (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) (i : Fin n) (j j' : Fin k) (hne : j ≠ j')
    -- The contacts x and y are at positions l and m. Position 0 is the first state
    -- and position (D.P i).length is the last state of the path.
    (l m : Fin ((D.P i).length + 1)) (hlm : l < m)
    (hx : ((D.P i).vertex l).1 ∈ (D.R j).vertices)
    (hy : ((D.P i).vertex m).1 ∈ (D.R j').vertices) :
    tPlus θ ((D.P i).vertex l) + 1 ≤ tMinus θ ((D.P i).vertex m) := by
  sorry

/-- Lemma K.6 (Simultaneous representatives). Under (M) and (F), linkages of order
u_j and heads of congestion four for each of the j sets give one mate-free path
per set, pairwise disjoint over H. -/
theorem simultaneousRepresentatives (hM : MarkedPath H q d A Ω M)
    (hb : 2 ≤ b₀) (hr : 2 ≤ r₀) (hF : NoFence H A r₀ b₀) (j : ℕ) (hj : 1 ≤ j)
    (Ψ : Subgraph H) (hΨ : Ψ.MateClosed) (S : Fin j → Set (State V))
    (hS : ∀ i, S i ⊆ Ψ.states ∧ MateFree (S i))
    (hlink : ∀ i, ∃ P : Fin (u q (s₀ b₀ r₀) j) → Path Ψ, Linkage P (S i) (mates (S i)))
    (hheads : ∀ i, HasHeads H A (S i)) :
    ∃ T : Fin j → Path Ψ, (∀ i, Representative (T i) (S i)) ∧
      Pairwise fun i j ↦ DisjointOver (T i).states (T j).states := by
  sorry

/-! ## K.6. A fence from segments of marks -/

/-- Lemma K.7 (A fence from disjoint segments of marks). Under (M), for c > q and d ≥ νn,
a mate-free subgraph of Γ_H contains an (r₀,b₀)-fence with anchoring congestion at most ten. -/
theorem anchoredFenceFromMarkedPathExplicit (hM : MarkedPath H q d A Ω M)
    (hb : 2 ≤ b₀) (hr : 2 ≤ r₀) (c : ℕ) (hc : q < c) :
    let s := s₀ b₀ r₀
    let n := max (2 * u q s c) (16 * c * z s)
    let cBar := cDense s n (1 / (2 * (c : ℝ)))
    let ν := 1 + c + c^2 * cBar
    ν * n ≤ d → HasAnchoredFence (cover H) A r₀ b₀ 10 := by
  sorry

/-! ### Segments in the proof of Lemma K.7

Split the first νn marks along M into ν blocks of n consecutive marks. The segment Eⱼ
(`R j` below) is the subpath of M from the first to the last mark of block j. At a vertex v
of Eⱼ, the state (v, τᵥ) on M is the departure and its mate (v, −τᵥ) is the arrival.

Let Sⱼ consist of the departures at the marks of Eⱼ. Choose a lightest Sⱼ-to-Sⱼ* linkage
of order n using the other segments as references. A reference is heavy for j if it meets
at least n/(2c) paths of this linkage over H. Assuming (F) for contradiction, Lemma K.5
bounds the number of such references for each j by c̄_d (`cBar`).
-/

/-- Choosing segments in the proof of Lemma K.7. Each index i forbids at most B indices in
`F i`. Choose c indices so none forbids any other. In the application, k = ν, B = c̄_d and
`F i` lists the references heavy for i. The image of the embedding `e` is the chosen set 𝓙. -/
theorem choosingSegments {c B : ℕ}
    (hc : 0 < c) (hk : 1 + c + c ^ 2 * B ≤ k)
    (F : Fin k → Finset (Fin k)) (hF : ∀ i, (F i).card ≤ B) :
    ∃ e : Fin c ↪ Fin k, ∀ i j, i ≠ j → e j ∉ F (e i) := by
  sorry

/-- Unbalanced cycles in the proof of Lemma K.7. Each mate-free return `T j` runs from a departure
at one vertex of `R j` to an arrival at another, meeting the segment over H only at its ends.
The return and the intervening subpath project to a closed walk of sign −1. Lemma K.1
gives an unbalanced cycle in H for each pair, vertex-disjoint across pairs. -/
theorem unbalancedCyclesFromReturns (hH : Loopless H) (R T : Fin k → Path (cover H))
    (hfree : ∀ j, MateFree (R j).states) (hret : ∀ j, Representative (T j) (R j).states)
    (hdis : Pairwise fun i j ↦ Disjoint ((R i).vertices ∪ (T i).vertices)
      ((R j).vertices ∪ (T j).vertices))
    (hends : ∀ j, (R j).vertices ∩ (T j).vertices = {(T j).first.1, (T j).last.1}) :
    ∃ C : Fin k → H.Cycle, (Pairwise fun i j ↦ Disjoint (Set.range (C i).vertex)
      (Set.range (C j).vertex)) ∧ ∀ j, (C j).Unbalanced ∧
        Set.range (C j).vertex ⊆ (R j).vertices ∪ (T j).vertices := by
  sorry

/-! ### Example at equality in Lemma K.7

Take q = 1, c = b₀ = r₀ = 2 and d = νn. Use a positive grid with 2d rows and d columns.
Join the right ends of rows i and i + d by a negative edge for 1 ≤ i ≤ d. Double every
edge with opposite choices of end signs so that every step lifts in both directions.
Draw the negative pairs as semicircles outside the grid. Distinct semicircles cross
once, so two vertex-disjoint unbalanced cycles would give closed plane curves crossing
an odd number of times.

Mark the first d vertices of the left column and follow them at sign +1. Fewer than
d deletions leave a full column and a full pair of rows. The column joins all intact
rows, and the negative edge of the intact pair allows a sign change. A single state
on that column serves as Ω_X for the marks on intact rows, at least d − |X| marks.
-/

/-! ## K.7. An anchored fence from a marked path -/

/-- Lemma K.8 (Anchored fence from a marked path). With c = q + 1 in Lemma K.7, the uniform
threshold d_* = max (ℓ₀ + 1) (νn) forces a mate-free fence with anchoring congestion at most ten
under (M). For every such fence with columns disjoint over H and every deletion |X| ≤ ℓ₀,
at most 100|X| columns are lost. -/
theorem anchoredFenceFromMarkedPath (q b₀ r₀ ℓ₀ : ℕ) (hb : 2 ≤ b₀) (hr : 2 ≤ r₀)
    (hℓ : 1 ≤ ℓ₀) :
    ∃ dStar : ℕ, ℓ₀ < dStar ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (H : SignedGraph V E) (d : ℕ)
        (A : Finset V) (Ω : Finset V → Set (State V)) (M : Path (cover H)),
        dStar ≤ d → MarkedPath H q d A Ω M →
        HasAnchoredFence (cover H) A r₀ b₀ 10 ∧
          ∀ F : Fence (cover H) r₀ b₀, F.MateFree → Anchored A F.col 10 →
            (Pairwise fun i j ↦ DisjointOver (F.col i).states (F.col j).states) →
            ∀ X : Finset V, X.card ≤ ℓ₀ → losses F X (Ω X) ≤ 100 * X.card := by
  sorry

/-! ## K.8. Mate orbits of strong components -/

open scoped Pointwise in
/-- Lemma K.9 (Mate orbits). The orbits partition the underlying vertices. After deletion,
both label sets are pointwise sums over the original orbits, and components refine in mate
pairs. Each self-mate component yields an unbalanced cycle, so a packing bound of q allows
at most q self-mate orbits. Paired components are mate-free and their cycles give words of
the same label. If all word labels of a paired orbit are zero, its cycle subgroup is trivial. -/
theorem mateOrbits (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) :
    -- (i) Both states belong to the same orbit, and distinct orbits are disjoint over H.
    ((∀ v : V, ∃ O ∈ orbits H ∅, ∀ ε : ℤˣ, (v, ε) ∈ ⋃₀ O) ∧
      ∀ O ∈ orbits H ∅, ∀ O' ∈ orbits H ∅, O ≠ O' →
        Disjoint (orbitVertices O) (orbitVertices O')) ∧
    -- (ii) Delete Y in the graphs H_O of the original orbits.
    ((∀ Y : Finset V,
      𝓢 H γ (surviving H Y) = ∑ O ∈ orbits H ∅, 𝓢 H γ (orbitEdges H O ∩ surviving H Y) ∧
      (𝓗 H γ (surviving H Y) : Set G) =
        ∑ O ∈ orbits H ∅, (𝓗 H γ (orbitEdges H O ∩ surviving H Y) : Set G)) ∧
      ∀ O ∈ orbits H ∅, 𝓗 H γ (orbitEdges H O) =
        AddSubgroup.closure {g | ∃ Ω ∈ O, ∃ C : DirectedCycle H, C.states ⊆ Ω ∧ C.label γ = g}) ∧
    -- (iii) Containment of components respects mates.
    (∀ X Ω', StrongComponent (delete H X) Ω' →
      ∃ Ω, StrongComponent (cover H) Ω ∧ Ω' ⊆ Ω ∧ mates Ω' ⊆ mates Ω) ∧
    -- (iv) A self-mate component contains a path between mates.
    ((∀ Ω, StrongComponent (cover H) Ω → Ω = mates Ω →
      (∃ x ∈ Ω, ∃ P : Path (cover H), P.states ⊆ Ω ∧ P.first = x ∧ P.last = mate x) ∧
      ∃ C : H.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ orbitVertices {Ω} ∧
        Set.range C.edge ⊆ orbitEdges H {Ω}) ∧
      ∀ q, H.PackingAtMost q → ((orbits H ∅).filter fun O ↦ O.ncard = 1).card ≤ q) ∧
    -- (v) Directed cycles in paired components give words of the same label.
    ∀ Ω, StrongComponent (cover H) Ω → Ω ≠ mates Ω →
      MateFree Ω ∧
      (∀ C : DirectedCycle H, C.states ⊆ Ω → C.WordWithLabel γ) ∧
      (𝓢 H γ (orbitEdges H (orbit Ω)) = {0} → 𝓗 H γ (orbitEdges H (orbit Ω)) = ⊥) := by
  sorry

/-- Lemma K.10 (Moving the labels into 𝓗(H)). Keep just the edges of the orbit graphs
with their original signs. A single labelling in G₀ = 𝓗(H) preserves both label sets
after every deletion, compared in G via the subgroup inclusion. -/
theorem movingLabelsIntoSubgroup (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) :
    let G₀ := 𝓗 H γ Set.univ
    let D := ⋃ O ∈ orbits H ∅, orbitEdges H O
    let H' := restrictEdges H D
    ∃ γ' : D → G₀, ∀ Y : Finset V,
      G₀.subtype '' 𝓢 H' γ' (surviving H' Y) = 𝓢 H γ (surviving H Y) ∧
      (𝓗 H' γ' (surviving H' Y)).map G₀.subtype = 𝓗 H γ (surviving H Y) := by
  sorry

/-- Lemma K.11 (Paired orbits). For a graph missing a word label, in each non-self-mate
component all surviving cycle labels lie in a proper subgroup after at most c_dir vertex
deletions. Paper II, Theorem 1.3 supplies c_dir for groups of order at most |G|. -/
theorem pairedOrbits (hG : 2 ≤ Fintype.card G) (cDir : ℕ)
    (hII : Wall.PackingGainsAfterDeletion.{0,0,0} (Fintype.card G) cDir)
    (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) (hmiss : 𝓢 H γ Set.univ ≠ Set.univ)
    (Ω : Set (State V)) (hΩ : StrongComponent (cover H) Ω) (hpair : Ω ≠ mates Ω) :
    ∃ (G₀ : AddSubgroup G) (X : Finset V), G₀ ≠ ⊤ ∧ X.card ≤ cDir ∧
      ∀ C : DirectedCycle H, C.states ⊆ Ω → C.states ⊆ (delete H X).states → C.label γ ∈ G₀ := by
  sorry

/-- Lemma K.12 (A marked path through a self-mate bramble). For d ≥ 1 and
F ≥ 2(q + 1)d(d + 1), nested nonempty self-mate strong components for all deletions
of size at most 2F give a mate-free path with d marks satisfying (M) for those components. -/
theorem markedPathThroughSelfMateBramble (H : SignedGraph V E) (hH : Loopless H)
    (hq : H.PackingAtMost q) (d F : ℕ) (hd : 1 ≤ d) (hF : 2 * (q + 1) * d * (d + 1) ≤ F)
    (Ω : Finset V → Set (State V))
    (hΩ : ∀ X : Finset V, X.card ≤ 2 * F →
      (Ω X).Nonempty ∧ StrongComponent (delete H X) (Ω X) ∧ Ω X = mates (Ω X))
    (hnest : ∀ X Y : Finset V, X ⊆ Y → Y.card ≤ 2 * F → Ω Y ⊆ Ω X) :
    ∃ (M : Path (cover H)) (A : Finset V), MarkedPath H q d A Ω M := by
  sorry

/-! ## K.9. Proof of Theorem 13.4(i) -/

variable {γ : E → G} {𝓢₀ : Set G} {cStar F : ℕ}

/-- Section K.9, Theorem 13.4(i), (a) (Persistence of word labels). Under the cost
bounds, deleting at most F vertices leaves 𝓢₀ unchanged. -/
theorem wordLabelsAfterDeletion (h : LargeCost H γ q 𝓢₀ cStar F)
    (X : Finset V) (hX : X.card ≤ F) : 𝓢 H γ (surviving H X) = 𝓢₀ := by
  sorry

/-- Section K.9, Theorem 13.4(i), (b) (Generation after deletion). Under the cost
bounds, the cycle labels still generate G after deleting at most F vertices. -/
theorem cycleLabelsAfterDeletion (h : LargeCost H γ q 𝓢₀ cStar F)
    (X : Finset V) (hX : X.card ≤ F) : 𝓗 H γ (surviving H X) = ⊤ := by
  sorry

/-- Section K.9, Theorem 13.4(i), (c) (Aperiodicity). Under the cost bounds, the set
of word labels has no nonzero translation period. -/
theorem wordLabelsAperiodic (h : LargeCost H γ q 𝓢₀ cStar F) :
    ∀ y : G, (fun x ↦ x + y) '' 𝓢₀ = 𝓢₀ → y = 0 := by
  sorry

/-- Section K.9, Theorem 13.4(i), (d) (Unique generating orbit). Under the cost bounds,
after deleting at most F vertices exactly one mate orbit has a nontrivial cycle
subgroup, and this subgroup is G. -/
theorem uniqueGeneratingOrbit (h : LargeCost H γ q 𝓢₀ cStar F)
    (X : Finset V) (hX : X.card ≤ F) :
    ∃ O ∈ orbits H X, 𝓗 H γ (orbitEdges H O) ≠ ⊥ ∧ 𝓗 H γ (orbitEdges H O) = ⊤ ∧
      ∀ O' ∈ orbits H X, 𝓗 H γ (orbitEdges H O') ≠ ⊥ → O' = O := by
  sorry

end

end GroupOptimization.DeltaModularIP.Words
