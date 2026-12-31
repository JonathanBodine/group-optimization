import GeneralDeltaIP.FiberCode.Call
import GeneralDeltaIP.Pinning.Run

/-! # The two vectors retained between successive pinning calls -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.PinCode

open Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin

variable {n : ℕ} (test : Box n → Bool) (I : Box n)

/-- Discard the transcript. Only the box after the first k pins is needed. -/
def state (k : ℕ) : Box n :=
  (pinSteps test ((List.finRange n).take k) I).1

private theorem append_one (js : List (Fin n)) (j : Fin n) :
    (pinSteps test (js ++ [j]) I).1 =
      let B := (pinSteps test js I).1
      B.pinAt j (test (B.pinAt j false)) := by
  induction js generalizing I with
  | nil => rfl
  | cons i is ih => exact ih _

theorem state_succ (j : Fin n) :
    state test I (j.val + 1) =
      (state test I j.val).pinAt j (test ((state test I j.val).pinAt j false)) := by
  unfold state
  rw [List.take_succ_eq_append_getElem (by simp), append_one]
  simp

theorem state_final (J : Task) (B : Box J.n) (c : Fin J.n → ℤ) (V : ℤ)
    (hu : ∃ x, J.fiber.Exact B x ∧ c ⬝ᵥ x ≤ V) :
    let y := (state (fun D ↦ J.answer D c (V + 1)) B J.n).lower
    J.fiber.Exact B y ∧ c ⬝ᵥ y ≤ V := by
  unfold state
  rw [List.take_of_length_le (by simp)]
  exact pinSteps_correct J.fiber B c V _ (fun D ↦ J.answer_iff D c (V + 1))
    (List.finRange J.n) (fun j hj ↦ False.elim (hj (List.mem_finRange j))) hu

/-- Every endpoint is a bit, even after a pin. This bounds the maximum
register width independently of the number and outcome of previous calls. -/
theorem storage (B : Box n) : size B.input ≤ size I.input + 3 := by
  have hw : B.input.width ≤ 3 := by
    have h (z : ℤ) (hl : 0 ≤ z) (hu : z ≤ 1) : RationalTape.ratSize (z : ℚ) ≤ 3 := by
      rcases (show z = 0 ∨ z = 1 by omega) with e | e <;> rw [e] <;> decide
    exact max_le
      (Value.rats_width fun j ↦ h (B.lower j) (B.bounds j).1
        ((B.bounds j).2.1.trans (B.bounds j).2.2))
      (Value.rats_width fun j ↦ h (B.upper j) ((B.bounds j).1.trans (B.bounds j).2.1)
        (B.bounds j).2.2)
  have he : B.input.words = I.input.words := by
    simp only [Box.input, Value.words, Value.integerVector, Value.rats_words]
  unfold size
  omega

end GroupOptimization.GeneralDeltaIP.Gain.PinCode
