import GeneralDeltaIP.Paper2.FlagFrame
import GeneralDeltaIP.Paper2.FlagShorten

/-! # The integer representatives on the two charts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

namespace Frame

variable (F : Frame X Y h k r)

def includeRows : (Fin r → ℤ) →+ (Fin k → ℤ) where
  toFun z t := ∑ j, if F.J j = t then z j else 0
  map_zero' := by ext; simp
  map_add' := by
    intro a b
    ext t
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by split <;> simp

def charge : (Fin r → ℤ) →+ F.B.Group := F.B.label.comp F.includeRows

theorem integral {z : Fin r → ℤ} (hz : F.charge z = 0) :
    Whole (intVec ℚ z ᵥ* F.T) := by
  have e : intVec ℚ (F.includeRows z) = (intVec ℚ z ᵥ* F.T) ∘ F.B.I := by
    ext t
    simp [intVec, includeRows,F.tail_at]
  have h := F.B.integral (z := F.includeRows z) hz
  rwa [Chart.lift,e,F.B.expand (F.tail_mem _)] at h

theorem mult (z : Fin r → ℤ) : Whole (intVec ℚ ((F.B.s : ℤ) • z) ᵥ* F.T) := by
  apply F.integral
  rw [map_zsmul, natCast_zsmul, ← F.B.card]
  let := Fintype.ofFinite F.B.Group
  rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

def Leads (j : Fin r) (y : Fin n → ℚ) : Prop :=
  (∀ i, i < j → F.coord y i = 0) ∧ 0 < F.coord y j

theorem coord_tail (u : Fin r → ℚ) : F.coord (u ᵥ* F.T) = u := by
  have h : F.base (u ᵥ* F.T) = 0 := by
    have hz : (u ᵥ* F.T) ∘ F.A.I = 0 := funext (F.tail_zero u)
    rw [base,hz,zero_vecMul]
  ext i
  rw [coord,h,F.tail_read,Pi.zero_apply,sub_zero]

theorem exists_lead (j : Fin r) : ∃ y ∈ Y, Whole y ∧ F.Leads j y := by
  let v : Fin r → ℤ := Pi.single j (1:ℤ)
  let u := intVec ℚ ((F.B.s : ℤ) • v)
  refine ⟨u ᵥ* F.T,F.tail_mem _,F.mult v,?_⟩
  rw [Leads,F.coord_tail]
  constructor
  · intro i hi
    simp [u,intVec,v,Pi.single_apply,ne_of_lt hi]
  · simp [u,intVec,v,F.B.pos]

def increment (w : Fin h → ℤ) (z : Fin r → ℤ) (i : Fin r) : ℚ :=
  (z i : ℚ) - Int.fract (F.A.lift w (F.col i))

def candidate (w : Fin h → ℤ) (z : Fin r → ℤ) : Fin n → ℚ :=
  F.A.lift w + F.increment w z ᵥ* F.T

theorem member (w z) : F.candidate w z ∈ Y :=
  Y.add_mem (F.sub (F.A.lift_mem _)) (F.tail_mem _)

theorem coord_candidate (w z) : F.coord (F.candidate w z) = F.increment w z := by
  have e : F.candidate w z ∘ F.A.I = intVec ℚ w := by
    ext i
    simp only [Function.comp_apply,candidate,Pi.add_apply,F.tail_zero,add_zero]
    exact congrFun (F.A.read _) i
  ext i
  rw [coord,base,e,candidate,Pi.add_apply,F.tail_read,Chart.lift,add_sub_cancel_left]

theorem change_second (w z z') (he : F.charge z = F.charge z')
    (hw : Whole (F.candidate w z)) : Whole (F.candidate w z') := by
  have eq : F.increment w z - F.increment w z' = intVec ℚ (z-z') := by
    ext i
    simp [increment,intVec]
  have hs : F.candidate w z - F.candidate w z' = intVec ℚ (z-z') ᵥ* F.T := by
    rw [candidate,candidate,add_sub_add_left_eq_sub,← sub_vecMul,eq]
  have ht := F.integral (z := z-z') (by rw [map_sub,he,sub_self])
  rw [← hs] at ht
  simpa using hw.sub ht

end Frame
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
