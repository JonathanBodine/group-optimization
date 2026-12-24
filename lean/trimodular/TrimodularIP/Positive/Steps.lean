import TrimodularIP.Positive.Singleton

/-!
# Small steps on tangent rays at denominator two or three
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable [Fintype ι] [Fintype κ] {p : ℤ} {q : ι ⊕ κ → ℤ}

theorem Chart.pos (h : Chart D F γ v p) : 0 < (p:ℝ) := by
  rcases h.prime with rfl|rfl <;> norm_num

theorem Chart.third (h : Chart D F γ v p) (hq : Circuit (T D F v).range q)
    (hd : T D F v y = realVec q) (hn : 0 ≤ q) :
    InQ3 D F (v + (1/3:ℝ) • y) := by
  apply slab.mpr
  intro i
  obtain ⟨a,ha⟩ := h.grid i
  have hb := abs_le.mp (h.bound q hq y hd i)
  have hp := h.pos
  have hlo : -3 ≤ (stacked D F *ᵥ y) i * p := by
    rw [← div_le_iff₀ hp,neg_div];exact hb.1
  have hhi := (le_div_iff₀ hp).mp hb.2
  have hl := slab.mp h.feasible i
  have ha₀ : 0 ≤ a := by
    exact_mod_cast ((mul_nonneg hp.le hl.1).trans_eq ha)
  have ha₁ : a ≤ p := by
    have := mul_le_mul_of_nonneg_left hl.2 hp.le
    exact_mod_cast (show (a:ℝ) ≤ p by linarith)
  have ht : 0 ≤ T D F v y i := by
    rw [hd]; change (0:ℝ) ≤ q i; exact_mod_cast (show 0 ≤ q i from hn i)
  rw [T_eval,inward] at ht
  rw [read_add,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  constructor
  · by_cases h0 : read D F v i = 0
    · simp [h0] at ht; linarith
    have hne : a ≠ 0 := by
      intro e; rw [e,Int.cast_zero] at ha; exact h0 ((mul_eq_zero.mp ha).resolve_left hp.ne')
    have h1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    apply nonneg_of_mul_nonneg_right _ hp
    nlinarith
  by_cases h1 : read D F v i = 1
  · simp [h1] at ht; linarith
  have hne : a ≠ p := by
    intro e; rw [e] at ha; exact h1 (mul_left_cancel₀ hp.ne' (ha.trans (mul_one _).symm))
  have hgap : (a:ℝ) + 1 ≤ p := by exact_mod_cast (show a+1 ≤ p by omega)
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith


theorem Chart.derivative (h : Chart D F γ v p) (hq : Circuit (T D F v).range q)
    (hd : T D F v y = realVec q) {ℓ : ι → ℝ} (hl : 0 ≤ ℓ) :
    ℓ ⬝ᵥ (realMat D *ᵥ y) ≤
      oldLoss D κ v ℓ ⬝ᵥ T D F v y + 3 * (ℓ ⬝ᵥ (realMat D *ᵥ v)) := by
  rw [old_eval,dotProduct,dotProduct,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · next e => simp [e]
  · next e =>
    obtain ⟨a,ha⟩ := h.grid (.inl i)
    rw [read_old] at ha
    have hv := (h.feasible.1 i).1.lt_of_ne (Ne.symm e)
    have ha₀ : 0 < a := by exact_mod_cast (show (0:ℝ) < a by rw [← ha]; exact mul_pos h.pos hv)
    have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hh : |(realMat D *ᵥ y) i| ≤ 3/(p:ℝ) := h.bound q hq y hd (.inl i)
    have he : (realMat D *ᵥ y) i ≤ 3 * (realMat D *ᵥ v) i := by
      apply (mul_le_mul_iff_left₀ h.pos).mp
      linarith [(le_div_iff₀ h.pos).mp (abs_le.mp hh).2]
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ ℓ i from hl i)]

end GroupOptimization.TrimodularIP.Positive
