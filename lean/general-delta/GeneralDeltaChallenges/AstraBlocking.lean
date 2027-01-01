import GeneralDeltaChallenges.PolynomialHits
import Mathlib.Data.Real.Basic

/-! # Lemma 15.1. Blocking a real supermodular reward -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.StableSets

open scoped Classical

open Finset PolyHit

variable {V H : Type} [DecidableEq V] [AddCommGroup H]

def Local (d : ℕ) (f : Finset V → H) :=
  ∃ (n : ℕ) (R : Fin n → Finset V) (a : Fin n → Finset V → H),
    (∀ i, (R i).card ≤ d) ∧ (∀ i, Uses (R i) (a i)) ∧ ∀ S, f S = ∑ i, a i S

structure Super (L : Finset (Finset V)) (F : Finset V → ℝ) : Prop where
  empty : ∅ ∈ L
  union : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∪ Y ∈ L
  inter : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∩ Y ∈ L
  zero : F ∅ = 0
  sup : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → F X + F Y ≤ F (X ∩ Y) + F (X ∪ Y)

def Blocking : Prop :=
  ∀ g d : ℕ, 1 ≤ g → 1 ≤ d → ∃ c : ℕ,
    ∀ {V H : Type} [Fintype V] [DecidableEq V] [AddCommGroup H] [Fintype H],
      Fintype.card H ≤ g → ∀ f : Finset V → H, Local d f →
        (∀ L F, Super L F → (∀ X ∈ L, 0 < F X → f X ≠ f ∅) →
          ∃ P : Finset V, P.card ≤ c ∧ ∀ X ∈ L, 0 < F X → (X ∩ P).Nonempty) ∧
        ((∀ X, X ≠ ∅ → f X ≠ f ∅) → Fintype.card V ≤ c)

end GroupOptimization.GeneralDeltaIP.Astra.StableSets
