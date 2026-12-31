import GeneralDeltaChallenges.LoosePorts

/-! # Symmetric integer prices and two times per state -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {U V : Type}

def SymmetricAssignment : Prop :=
  ∀ {U : Type} (E : U → U → Prop) (A : Finset U), (∀ ⦃x y⦄, E x y → E y x) →
    ∀ c : U → U → ℤ, (∀ x y, c x y = c y x) → Covers E A →
      ∃ (σ : U → U) (u : U → ℤ), Set.BijOn σ A A ∧ (∀ x ∈ A, E x (σ x)) ∧
        (∀ x ∈ A, ∀ y ∈ A, E x y → u x + u y ≤ 2 * c x y) ∧
        (∀ x ∈ A, u x + u (σ x) = 2 * c x (σ x))

def RecoverLinkage : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S : Finset (State V)), Sheet S →
    Covers (Edge D) (available S) → Joins D S (S.image mate) S.card

def tin (u : State V → ℤ) (x : State V) := u (mate x)

def tout (u : State V → ℤ) (x : State V) := -u x

/-- Times are monotone on the rerouting. Strict jumps within a
state occur only on the linkage. Reference arcs are free. -/
structure Timed {D : Digraph (State V)} {n : ℕ}
    (H : Digraph (State V)) (u : State V → ℤ) (L : Linkage D n) : Prop where
  node : ∀ x, tin u x ≤ tout u x
  used : ∀ x, tin u x < tout u x → L.UsesVertex x
  free : ∀ ⦃x y⦄, H.Adj x y → tin u y ≤ tout u x
  step : ∀ ⦃x y⦄, L.arcGraph.Adj x y → tout u x ≤ tin u y
  paid : ∀ ⦃x y⦄, L.arcGraph.Adj x y → ¬ H.Adj x y → tout u x < tin u y

/-- We may choose a smaller secondary reference graph after seeing
the prices. The same times work for each such choice. -/
def TimeChoice : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D H : Digraph (State V)),
    Displays f D → Displays f H → H ≤ D → ∀ S n, Sheet S → Joins D S (S.image mate) n →
    ∃ T ⊆ S, n ≤ T.card ∧ T.card ≤ 2*n ∧ ∃ u : State V → ℤ,
      ∀ G : Digraph (State V), G ≤ H → ∃ L : Linkage D T.card,
        L.starts = T ∧ L.ends = T.image mate ∧ Timed H u L ∧ RelMinimal L G

end GroupOptimization.GeneralDeltaIP.Flow
