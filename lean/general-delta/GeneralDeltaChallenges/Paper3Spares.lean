import GeneralDeltaChallenges.RouteCut

/-! # Rooted sets and adjacent spares in a clique model (Lemma 3.12) -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Routing Signed

/-- Branches indexed by terminals and spares. Disjointness and the last
condition force exactly one terminal in each rooted set and none in the
spares. Only the spares have to be adjacent to every other branch. -/
def WithSpares {V : Type} (G : Net V) (Z : Set V) (t : ℕ) : Prop :=
  ∃ L : (Z ⊕ Fin t) → Set V, (∀ i, (L i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
    (∀ i, Connected G (L i)) ∧
    (∀ a : Fin t, ∀ j, Sum.inr a ≠ j → ∃ b, Joins G (L (.inr a)) (L j) b) ∧
    ∀ z : Z, z.val ∈ L (.inl z)

/-- Ignore edge signs. An ordinary simple graph uses the same sign on
each edge. The lower bound is the floor of 3r/2 plus t. -/
def RootedSpares : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z : Set V) (t : ℕ), 1 ≤ Z.ncard → 1 ≤ t →
    Full G C → Free G C Z → 3 * Z.ncard / 2 + t ≤ Fintype.card I →
    WithSpares G Z t

end GroupOptimization.GeneralDeltaIP.Paper.S3
