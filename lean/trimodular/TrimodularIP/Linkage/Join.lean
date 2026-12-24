import TrimodularIP.Linkage.ShiftLift
import TrimodularIP.Obstruction.Transport

/-! # Bounding a difference on the contraction by adjoining the contracted ray -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


open GroupOptimization.TrimodularIP.Obstruction
variable {s : ℕ} {B : Matrix (Fin n) (Fin s) ℤ} {A : Matrix (Fin s) (Fin n) ℤ}
  {σ : ι → ι} {t : Fin s → ℝ}
  {C : Contract D F r B A σ}


theorem contraction_joint (h : LocalData D F γ I) (hr : PositionRay D r)
    (C : Contract D F r B A σ) (ht : Pivot (D.submatrix σ id * B) t i) :
    Joint D ![realMat B *ᵥ t,realVec r] := by
  obtain ⟨j,hj,hj'⟩ := C.zero
  have hs (l) : position D (σ l) (realVec r) = 0 := by
    rw [position_apply,← realVec_mulVec]
    simp [C.kept]
  have hjr : position D j (realVec r) = 1 := by rw [position_apply,← realVec_mulVec];simp [hj]
  have hjB (t) : position D j (realMat B *ᵥ t) = 0 := hj' _
  have he (i) : position D (σ i) (realMat B *ᵥ t) =
      position (D.submatrix σ id * B) i t := (Contract.eval_real t i).symm
  refine ⟨![σ i,j],?_,?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [hs,hjr,hjB,he,ht.1]
  intro y hz hp
  have hA : realMat A *ᵥ y = 0 := by
    apply ht.2
    · intro l hl
      rw [position_apply,C.project_real]
      apply hz (σ l)
      intro a
      fin_cases a <;> simp [hs,he,hl]
    rw [position_apply,C.project_real]
    exact hp 0
  obtain ⟨a,ha⟩ := C.residual_real h.rows hr y
  rw [hA,mulVec_zero] at ha
  have hh := congrArg (position D j) ha
  have hy : position D j y = 0 := hp 1
  simp [hjr,hy] at hh
  simpa [hh.symm] using ha.symm

theorem projected_center (F : Matrix κ (Fin n) ℝ) (B : Matrix (Fin n) (Fin s) ℤ)
    (k : κ) (t : Fin s → ℝ) : centered (F * realMat B) k t = centered F k (realMat B *ᵥ t) := by
  change -((F * realMat B) *ᵥ t) k = -(F *ᵥ (realMat B *ᵥ t)) k
  rw [mulVec_mulVec]

theorem contraction_difference (h : LocalData D F γ I) (hr : PositionRay D r)
    (C : Contract D F r B A σ) (ht : Pivot (D.submatrix σ id * B) t i)
    (hk : centered F k (realVec r) = -1) (hl : centered F l (realVec r) = -1) :
    |(centered (F * realMat B) k - centered (F * realMat B) l) t| ≤ 1 := by
  have hh := Caps.centeredMinor h.rows (contraction_joint h hr C ht) ![k,l] ![0,1]
  rw [LinearMap.sub_apply,projected_center,projected_center]
  norm_num [Matrix.det_fin_two,hk,hl] at hh
  rw [← abs_neg]
  convert hh using 2
  ring

end GroupOptimization.TrimodularIP.Linkage
