import TrimodularIP.Reduction.Compress
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Answer

/-! # Sign preservation for rational objectives and arbitrary displays -/
noncomputable section
namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupConstrainedIP.Certificates
open scoped Classical
open SignType

variable {n N : ℕ}

theorem represents (w : Fin n → ℚ) : ∃ v : Fractions n, v.val = w :=
  ⟨⟨fun j ↦ (w j).num, fun j ↦ (w j).den, fun j ↦ (w j).den_pos⟩,
    funext fun j ↦ Rat.num_div_den (w j)⟩

def SameSigns (w : Fin n → ℚ) (u : Fin n → ℤ) (N : ℕ) : Prop :=
  ∀ z : Fin n → ℤ, (∑ j, |z j|) < (N : ℤ) →
    sign (u ⬝ᵥ z) = sign (w ⬝ᵥ intVec ℚ z)

theorem rational_signs (w : Fractions n) {u : Fin n → ℤ} (h : Preserves (clearVec w) u N) :
    SameSigns w.val u N := by
  intro z hz
  have he : ((clearVec w ⬝ᵥ z : ℤ) : ℚ) = (factor w : ℚ) * (w.val ⬝ᵥ intVec ℚ z) := by
    rw [← smul_eq_mul,← smul_dotProduct,← cleared]
    simp [dotProduct,intVec]
  have hp : 0 ≤ u ⬝ᵥ z ↔ 0 ≤ w.val ⬝ᵥ intVec ℚ z := by
    rw [h z hz]
    calc
      _ ↔ 0 ≤ ((clearVec w ⬝ᵥ z : ℤ) : ℚ) := by norm_cast
      _ ↔ _ := by rw [he,mul_nonneg_iff_of_pos_left (posQ w)]
  have hm : u ⬝ᵥ z ≤ 0 ↔ w.val ⬝ᵥ intVec ℚ z ≤ 0 := by
    have hn := h (-z) (by simpa using hz)
    rw [dotProduct_neg,dotProduct_neg,neg_nonneg,neg_nonneg] at hn
    rw [hn]
    calc
      _ ↔ ((clearVec w ⬝ᵥ z : ℤ) : ℚ) ≤ 0 := by norm_cast
      _ ↔ _ := by rw [he,← neg_nonneg,← mul_neg,mul_nonneg_iff_of_pos_left (posQ w),neg_nonneg]
  rcases lt_trichotomy (u ⬝ᵥ z) 0 with hn | h0 | hs
  · rw [sign_neg hn,sign_neg (lt_of_not_ge (mt hp.mpr hn.not_ge))]
  · have h0' := le_antisymm (hm.mp h0.le) (hp.mp h0.ge)
    rw [h0,h0',sign_zero,sign_zero]
  rw [sign_pos hs,sign_pos (lt_of_not_ge (mt hm.mpr hs.not_ge))]

end GroupOptimization.TrimodularIP.Short
