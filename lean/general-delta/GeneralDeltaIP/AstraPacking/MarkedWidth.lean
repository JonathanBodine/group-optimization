import GeneralDeltaIP.AstraPacking.FiniteBox
import GeneralDeltaIP.AstraPacking.Overlap

/-! # Lemma 17.5. Large width forces a marked packing -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

open Marks

theorem markedWidth : MarkedWidth := by
  intro N h r d p T W hr s hp hd large w a wide test
  have pos : 0 < d := by
    obtain ⟨I,i⟩ := s.pivot
    exact (Int.natAbs_pos.mpr i).trans_le (s.bound I)
  have c : 0 < (4 : ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hr.ne')
  rcases le_or_gt w 0 with neg|hw
  · refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i ↦ i.elim,fun i ↦ i.elim,
      fun i ↦ by simp,?_⟩
    rw [sum_of_isEmpty]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) neg)
      (by positivity)
  obtain ⟨b,u⟩ := common s
  obtain ⟨S,fin,zero,rat,width,sub⟩ := witnesses u W wide
  obtain ⟨v,x,mark,box,k,e⟩ := marked_level fin zero rat width hw sub test
  apply closed s hp hd large mark box k e (by positivity)
  unfold flatConstant
  field_simp

end GroupOptimization.GeneralDeltaIP.AstraPacking