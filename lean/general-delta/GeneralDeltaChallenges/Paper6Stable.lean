import GeneralDeltaChallenges.PolynomialStable

/-! # Lemma 6.6, strong weighted optimization and a simultaneous list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Finset Stable GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ}

/-- The input is the graph, the active vertices and their integer weights.
No group or label tests are supplied. -/
def StableList (g d : ℕ) (G : Stable.Graph (Fin n)) (A : Finset (Fin n))
    (w : Fin n → ℤ) (X : List (Finset (Fin n))) : Prop :=
  (∀ Y ∈ X, Y ⊆ A ∧ Stable.Independent G Y) ∧
    ∀ {H : Type} [AddCommGroup H] [Fintype H], Fintype.card H ≤ g →
      ∀ {b : ℕ} (R : Fin b → Finset (Fin n)) (f : Fin b → Finset (Fin n) → H),
        (∀ i, (R i).card ≤ d) → (∀ i, PolyHit.Uses (R i) (f i)) →
        ∀ α : H, ∀ Y ⊆ A, Stable.Independent G Y → ∑ i, f i Y = α →
          ∃ Z ∈ X, ∑ i, f i Z = α ∧ ∑ v ∈ Y, w v ≤ ∑ v ∈ Z, w v

def listBits (X : List (Finset (Fin n))) : Value :=
  .vec X.length fun j ↦ (Numbering.fin n).bits (X.get j)

/-- Lemma 6.6(2). Producing the list itself within the dimension-only
time budget also bounds the number of entries. -/
def StableLists : Prop :=
  ∀ g d k : ℕ, ∃ (q : ICode) (u e : ℕ),
    ∀ {n : ℕ} (G : Stable.Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
      Stable.Pack G A k → Runs q u e n (Stable.input G A w)
        fun out ↦ ∃ X, out = listBits X ∧ StableList g d G A w X

/-- Lemma 6.6(1), weighted stable-set optimization. -/
def StrongStable : Prop :=
  ∀ k : ℕ, ∃ (q : ICode) (u e : ℕ),
    ∀ {n : ℕ} (G : Stable.Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
      Stable.Pack G A k → Runs q u e n (Stable.input G A w)
        fun out ↦ ∃ Y, out = (Numbering.fin n).bits Y ∧ Stable.Optimum G A w Y

end GroupOptimization.GeneralDeltaIP.Paper.S6
