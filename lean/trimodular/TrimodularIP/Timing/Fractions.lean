import TrimodularIP.Timing.Prepare

/-!
Floors and ceilings of the working vertex and its image via exact integer division.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} (M : Mat ℤ m n) (b : Vec ℤ m) (v : Fractions n)

def imageNum : Vec ℤ m := M *ᵥ clearVec v

theorem image_eq (i : Fin m) :
    ((imageNum M v i : ℤ) : ℚ) / factor v = (overQ M *ᵥ v.val) i := by
  apply (div_eq_iff (posQ v).ne').mpr
  have he : intVec ℚ (imageNum M v) = (factor v : ℚ) • (overQ M *ᵥ v.val) := by
    rw [imageNum,← CircuitRows.product,cleared,mulVec_smul]
  simpa [intVec,mul_comm] using congrFun he i

theorem shift_eq : shift v.val = fun j ↦ v.num j / (v.den j : ℤ) := by
  ext j
  simp [shift,Fractions.val,Int.floor_div_natCast]

theorem lo_eq (i : Fin m) :
    lower M v.val i =
      - ((- imageNum M v i) / (factor v : ℤ)) - (M *ᵥ shift v.val) i - 3*(n:ℤ) := by
  have hr : (3:ℚ)*n = ((3*(n:ℤ) : ℤ) : ℚ) := by simp
  rw [lower,offset,hr,Int.ceil_sub_intCast,Int.ceil_sub_intCast,← image_eq]
  have hf : ⌊-((imageNum M v i : ℚ) / factor v)⌋ = -⌈(imageNum M v i : ℚ) / factor v⌉ :=
    Int.floor_neg
  rw [← neg_div,Int.floor_div_natCast,← Int.cast_neg,Int.floor_intCast] at hf
  omega

theorem up_eq (i : Fin m) :
    upper M b v.val i = min
      (imageNum M v i / (factor v : ℤ) - (M *ᵥ shift v.val) i + 3*(n:ℤ))
      (b i - (M *ᵥ shift v.val) i) := by
  have hr : (3:ℚ)*n = ((3*(n:ℤ) : ℤ) : ℚ) := by simp
  rw [upper,offset,hr,Int.floor_add_intCast,Int.floor_sub_intCast,← image_eq,
    Int.floor_div_natCast,Int.floor_intCast]

end GroupOptimization.TrimodularIP.Short.Translation
