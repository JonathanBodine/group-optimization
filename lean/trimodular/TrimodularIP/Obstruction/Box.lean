import TrimodularIP.Obstruction.Midpoint

/-! # The inward position matrix at a lift -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable {p : ι}

def flips (D : Matrix ι (Fin n) ℤ) (x : Fin n → ℝ) : Matrix ι (Fin n) ℤ :=
  Matrix.of fun i j ↦ if position D i x = 0 then D i j else -D i j

def Box (D : Matrix ι (Fin n) ℤ) (y : Fin n → ℝ) :=
  ∀ i, 0 ≤ position D i y ∧ position D i y ≤ 1

omit [Fintype ι] in
theorem flips_eval (D : Matrix ι (Fin n) ℤ) (x y : Fin n → ℝ) (i : ι) :
    (realMat (flips D x) *ᵥ y) i = if position D i x = 0 then position D i y else -position D i y := by
  by_cases hi : position D i x = 0 <;>
    simp [flips,hi,show position D i y = _ from position_apply,mulVec,dotProduct,realMat]

omit [Fintype ι] in
theorem flips_zero (D : Matrix ι (Fin n) ℤ) (x y : Fin n → ℝ) (i : ι) :
    (realMat (flips D x) *ᵥ y) i = 0 ↔ position D i y = 0 := by
  rw [flips_eval]
  split <;> simp

omit [Fintype ι] in
theorem flips_unit (h : MassRows D F γ) (x : Fin n → ℝ) : (flips D x).IsTotallyUnimodular := by
  have hm : SquareMinorBound (realMat (flips D x)) 1 := by
    apply SquareMinorBound.select (show SquareMinorBound (stacked D F) 1 from h.minors)
    intro i
    by_cases hi : position D i x = 0
    · exact ⟨.inl i,1,abs_one,fun j ↦ by simp [flips,hi,realMat,stacked]⟩
    exact ⟨.inl i,-1,by norm_num,fun j ↦ by simp [flips,hi,realMat,stacked]⟩
  intro k A B _ _
  apply (Polyhedra.sign_iff_abs_le _).mpr
  have hh := hm k A B
  rw [show ((realMat (flips D x)).submatrix A B).det =
    (((flips D x).submatrix A B).det:ℝ) from (Int.cast_det _).symm] at hh
  exact_mod_cast hh

theorem flips_step (h : LocalData D F γ I) (hx : x ∈ Lifts D I p)
    (hy : Box D y) : 0 ≤ realMat (flips D x) *ᵥ (y-x) := by
  obtain ⟨r,hr,rfl⟩ := hx
  intro i
  rw [flips_eval,map_sub]
  rcases position_bit h.rows hr.1 i with hi|hi <;> norm_num [hi] <;> linarith [hy i]

variable {v : ι → ℤ}

theorem flips_end (h : LocalData D F γ I) (hx : x ∈ Lifts D I p)
    (hv : Circuit (columns (flips D x)) v) (hn : 0 ≤ v)
    (he : realMat (flips D x) *ᵥ d = realVec v) : Box D (x+d) := by
  obtain ⟨r,hr,rfl⟩ := hx
  intro i
  have hh := congrFun he i
  rw [flips_eval] at hh
  have hu : 0 ≤ realVec v i ∧ realVec v i ≤ 1 := by
    have hi := (UnitSpace.of_columns (flips_unit h.rows (realVec r))).unit _ hv i
    simp only [realVec_apply]
    exact_mod_cast (show 0 ≤ v i ∧ v i ≤ 1 from ⟨hn _,(abs_le.mp hi).2⟩)
  simp only [realVec_apply] at hu
  rw [map_add]
  rcases position_bit h.rows hr.1 i with hi|hi <;> norm_num [hi] at hh ⊢ <;>
    constructor <;> linarith

theorem flips_pivot (h : MassRows D F γ) (hv : Circuit (columns (flips D x)) v)
    (he : realMat (flips D x) *ᵥ d = realVec v) (hi : position D i d = 1) : Pivot D d i := by
  refine ⟨hi,fun y hy hy' ↦ ?_⟩
  have hz : realMat (flips D x) *ᵥ y = 0 := by
    apply elementary_zero (i := i) hv.elementary ⟨y,rfl⟩ _ _ ((flips_zero _ _ _ _).mpr hy')
    · intro j hj he'
      rw [← he,flips_zero] at he'
      exact hj ((flips_zero _ _ _ _).mpr (hy j he'))
    rw [← he,Ne,flips_zero,hi]
    exact one_ne_zero
  apply h.rounding.injective
  rw [mulVec_zero]
  exact funext fun j ↦ (flips_zero _ _ _ _).mp (congrFun hz j)

end GroupOptimization.TrimodularIP.Obstruction
