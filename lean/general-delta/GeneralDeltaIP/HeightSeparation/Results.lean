import GeneralDeltaIP.HeightSeparation.Step

/-!
# Simultaneous separation by successive perturbations

Start at three quarters of each weight. At every pair, spend half the
remaining margin to separate that pair, retaining the other half both
at the ends of the allowed weight intervals and on all earlier pairs.
For at most `k` vertices the resulting constant is `2^(k*k + 2)`.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

namespace Separation

variable {V I : Type} [DecidableEq V] [Fintype I] (S : I → Finset V) (w : I → ℝ)

def margin (m : ℕ) : ℝ := 1 / (2 : ℝ) ^ (m + 2)

theorem margin_pos (m) : 0 < margin m := by unfold margin; positivity

private theorem margin_step (m) : margin m = 2 * margin (m + 1) := by
  unfold margin
  rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
  ring

/-- An error of size at most half the old lower bound leaves the
other half intact. -/
private theorem retain {g e t : ℝ} (old : 2 * t ≤ |g|) (err : |e| ≤ t) : t ≤ |g + e| := by
  have h : |g| ≤ |g + e| + |e| := by simpa using abs_sub (g + e) e
  linarith

theorem separate (hw : ∀ i, 0 ≤ w i) (B : Finset (V × V)) :
    ∃ u : I → ℝ,
      (∀ i, w i / 2 + margin B.card * w i ≤ u i ∧ u i ≤ w i - margin B.card * w i) ∧
      ∀ p ∈ B, margin B.card * cutDistance S w p.1 p.2 ≤
        |cutHeight S u p.1 - cutHeight S u p.2| := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨fun i ↦ 3 * w i / 4, fun i ↦ ?_, by simp⟩
    rw [card_empty]
    norm_num [margin]
    constructor <;> linarith
  | @insert p B hp ih =>
    obtain ⟨u, box, prev⟩ := ih
    have pos := margin_pos (B.card + 1)
    obtain ⟨c, hc, sep⟩ := reinforce (cutHeight S u p.1 - cutHeight S u p.2)
      (cutDistance S w p.1 p.2) pos
    rw [card_insert_of_notMem hp]
    refine ⟨u + c • direction S w p.1, ?_, ?_⟩
    · intro i
      have size : |c * direction S w p.1 i| = margin (B.card + 1) * w i := by
        rw [abs_mul, hc]
        unfold direction
        split <;> simp [abs_of_nonneg (hw i)]
      have b := box i
      rw [margin_step B.card] at b
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> linarith [abs_le.mp size.le]
    · intro q hq
      rw [gap_add]
      rcases mem_insert.mp hq with rfl | hq
      · rw [aligned]
        exact sep
      apply retain
      · rw [← mul_assoc, ← margin_step]
        exact prev q hq
      · rw [abs_mul, hc]
        exact mul_le_mul_of_nonneg_left (bounded S w hw _ _ _) pos.le

end Separation

open Separation

theorem heightSeparation : HeightSeparation := by
  intro k
  refine ⟨(2 : ℝ) ^ (k * k + 2), by positivity, ?_⟩
  intro V I _ _ _ S w hw A hk
  obtain ⟨u, box, gap⟩ := separate S w hw (A ×ˢ A)
  have size : (A ×ˢ A).card ≤ k * k := by rw [card_product]; exact Nat.mul_le_mul hk hk
  refine ⟨u, fun i ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have slack := mul_nonneg (margin_pos (A ×ˢ A).card).le (hw i)
    constructor <;> linarith [box i]
  · have g := gap (x, y) (mem_product.mpr ⟨hx, hy⟩)
    unfold margin at g
    rw [one_div, inv_mul_eq_div] at g
    exact ((div_le_iff₀' (by positivity)).mp g).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right size 2))
        (abs_nonneg _))

end GroupOptimization.GeneralDeltaIP.Packing
