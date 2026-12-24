import TrimodularIP.Linkage.Corner
import TrimodularIP.Rounding.Rays

/-! # Integral prescribed readings at a corner of a cone fiber -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset

variable {ι κ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {x : Fin n → ℝ} {w : ι → ℝ}

/-- TU rounding preserves zeros and prescribed integral readings. The
difference therefore vanishes by the corner criterion. Identity rows
recover integral coordinates from integral position readings. -/
theorem Corner.integral (hv : Corner D I x) (h : RoundingRows D F γ)
    (htu : D.IsTotallyUnimodular) (he : Over D I x w)
    (hw : ∀ i ∈ I, ∃ m : ℤ, w i = m) : ∃ z : Fin n → ℤ, realVec z = x := by
  have hm : realMat D *ᵥ x ∈ columns D := ⟨x,rfl⟩
  obtain ⟨q,hq,hb,_⟩ := (UnitSpace.of_columns htu).round hm 0
  obtain ⟨z,hz⟩ := h.lift hq
  have fix (i : ι) (m : ℤ) (hi : (realMat D *ᵥ x) i = m) :
      (realMat D *ᵥ realVec z) i = (realMat D *ᵥ x) i := by
    have bounds := hb i
    rw [hi,Int.floor_intCast,Int.ceil_intCast] at bounds
    rw [← realVec_mulVec,hz,realVec_apply,le_antisymm bounds.2 bounds.1,hi]
  refine ⟨z, sub_eq_zero.mp (hv _ (mem_kernel.mpr ?_) ?_)⟩
  · intro i hi
    obtain ⟨m,hm⟩ := hw i hi
    rw [mulVec_sub,Pi.sub_apply,sub_eq_zero]
    exact fix i m ((he i hi).trans hm)
  intro i hi
  rw [map_sub,sub_eq_zero]
  exact fix i 0 (by simpa [position_apply] using hi)

end GroupOptimization.TrimodularIP.Linkage
