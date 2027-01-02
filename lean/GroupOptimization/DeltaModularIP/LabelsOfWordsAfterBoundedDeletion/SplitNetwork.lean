module

public import Challenges.DeltaModularIP.Shared.Words

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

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

/-! ## K.4. Dense contacts -/

/-- Lemma K.5. The common fence size s₀. -/
def s₀ (b₀ r₀ : ℕ) := max (max b₀ r₀) 2

/-- Lemma H.3. The number k_s of longitudinal paths Πⱼ, with d = (s + 1)². -/
def fenceK (s : ℕ) :=
  let d := (s + 1)^2
  let J := d * (2 * d + 1)
  1 + d * (J + 1)^d

/-- Lemma H.3. The number w_s of traversals Cᵢ, each meeting every Πⱼ. -/
def fenceW (s : ℕ) :=
  let d := (s + 1)^2
  d * d^2 * 2^(fenceK s * (fenceK s - 1))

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

/-! ## K.5–K.7. Representatives, cycles and fences -/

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

/-- Section K.8. The smallest size of a deletion giving equality of 𝓢 and 𝓗. -/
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

end GroupOptimization.DeltaModularIP.Words
