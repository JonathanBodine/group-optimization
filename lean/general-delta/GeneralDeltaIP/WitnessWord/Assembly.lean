import GeneralDeltaChallenges.WingBudget
import GeneralDeltaIP.BlockWitness.Results
import GeneralDeltaIP.WingParts.Basic

/-! # Assembling the diagnostic words

Every private block chooses its own witness among the exports of
private words. Keeping the selected coordinates in their own blocks
gives one word realizing all these exports simultaneously.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

variable {I : Type} {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ}
  {P : Matrix (Fin r) (Fin N) ℤ}

private theorem select (D : Wings I M P) (one : M *ᵥ (1 : Fin N → ℤ) = 0) (b : I) :
    ∃ x, Word M x ∧ ∀ η, Signs η → D.value b 1 ≠ 0 →
      D.polarity b ⬝ᵥ D.value b x = 0 → η ⬝ᵥ D.value b 1 = 0 →
      η ⬝ᵥ D.value b x = 0 → ∀ y, Word M y → η ⬝ᵥ D.value b y = 0 := by
  let W := {w | ∃ y, Word M y ∧ D.value b y = w}
  have supp : ∀ w ∈ W, OnSites (D.sites b) w := by
    rintro _ ⟨y, hy, rfl⟩
    exact D.support (hy.portion D b) (portion_part _ _ _)
  have base : D.value b 1 ∈ W := ⟨1, ⟨fun _ ↦ Or.inr rfl, one⟩, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, test⟩ := blockWitness _ (D.arity b) _ (D.signs b) W supp _ base
  exact ⟨x, hx, fun η s ne a t w y hy ↦ test η s ne a t w _ ⟨y, hy, rfl⟩⟩

theorem witnessWord : WitnessWord := by
  intro N h r I _ M P D one
  choose y word test using select D one
  let x := ∑ b, portion D.owner b (y b)
  have entry (i) : x i = y (D.owner i) i := by
    simp [x, Finset.sum_apply, portion]
  have eq (b) : D.value b x = D.value b (y b) := by
    unfold Wings.value
    apply congrArg (P *ᵥ ·)
    funext i
    by_cases own : D.owner i = b
    · simp [portion, entry, own]
    simp [portion, own]
  refine ⟨x, ⟨fun i ↦ by rw [entry]; exact (word _).1 i, ?_⟩, ?_⟩
  · unfold x
    rw [mulVec_sum]
    exact sum_eq_zero fun b _ ↦ (Word.portion (word b) D b).2
  intro b
  rw [eq]
  exact test b

end GroupOptimization.GeneralDeltaIP.Flow
