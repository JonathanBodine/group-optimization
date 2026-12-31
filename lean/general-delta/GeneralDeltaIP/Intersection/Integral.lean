import GeneralDeltaIP.Intersection.Shared
import GeneralDeltaIP.Nested.Results
import GeneralDeltaIP.PivotExtension.Results
import GeneralDeltaIP.JointBound.Results

/-! # Integer pivots and the joint determinant bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Matrix Module Saturation Cap

variable {ι J K A B : Type} {L X Y : Submodule ℚ (ι → ℚ)}

theorem display_det [Fintype J] [DecidableEq J] (b : Basis J ℤ (integralPoints L)) (I : J → ι) :
    |((display b).submatrix id I).det| =
      ((Matrix.of fun i j : J ↦ (b i).val (I j)).det.natAbs : ℚ) := by
  let M := Matrix.of fun i j : J ↦ (b i).val (I j)
  have he : (display b).submatrix id I = M.map fun x ↦ (x : ℚ) := rfl
  rw [he,← Int.cast_det,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

/-- A nonzero joint pivot has magnitude at least one. The last rows need
not be a saturated lattice basis of the sum for this inequality. -/
theorem joint_unit [Fintype K] [Fintype A] [Fintype B] [DecidableEq K]
    [DecidableEq A] [DecidableEq B]
    (z : Basis K ℤ (integralPoints L)) (x : Basis (K ⊕ A) ℤ (integralPoints X))
    (y : Basis (K ⊕ B) ℤ (integralPoints Y)) (e : K ⊕ A ⊕ B → ι)
    (h : ((fromRows (display z) (fromRows (tail x) (tail y))).submatrix id e).det ≠ 0) :
    1 ≤ |((fromRows (display z) (fromRows (tail x) (tail y))).submatrix id e).det| := by
  let Z : Matrix K ι ℤ := Matrix.of fun i ↦ (z i).val
  let P : Matrix A ι ℤ := Matrix.of fun i ↦ (x (.inr i)).val
  let Q : Matrix B ι ℤ := Matrix.of fun i ↦ (y (.inr i)).val
  let M := (fromRows Z (fromRows P Q)).submatrix id e
  have he : (fromRows (display z) (fromRows (tail x) (tail y))).submatrix id e =
      M.map fun a ↦ (a : ℚ) := by
    ext (i | i | i) j <;> rfl
  rw [he,← Int.cast_det] at h ⊢
  have hn : M.det ≠ 0 := by exact_mod_cast h
  exact_mod_cast Int.one_le_abs hn

variable [Fintype ι] [Fintype K] [Fintype A] [Fintype B] [DecidableEq K]
  [DecidableEq A] [DecidableEq B]

theorem display_bound [Fintype J] [DecidableEq J] (b : Basis J ℤ (integralPoints L)) (I : J → ι) :
    |((display b).submatrix id I).det| ≤ (rho L : ℚ) := by
  rw [display_det]
  exact_mod_cast maximal_bound b I

theorem bound_of_bases (z : Basis K ℤ (integralPoints (X ⊓ Y)))
    (x : Basis (K ⊕ A) ℤ (integralPoints X)) (y : Basis (K ⊕ B) ℤ (integralPoints Y))
    (hx : ∀ i, (x (.inl i)).val = (z i).val) (hy : ∀ i, (y (.inl i)).val = (z i).val) :
    rho (X ⊓ Y) ≤ (Fintype.card A + Fintype.card B).choose (Fintype.card A) * rho X * rho Y := by
  obtain ⟨I,hI⟩ := attains z
  have he : |((display z).submatrix id I).det| = (rho (X ⊓ Y) : ℚ) := by
    rw [display_det,hI]
  have hz : ((display z).submatrix id I).det ≠ 0 := by
    apply abs_pos.mp
    rw [he]
    exact_mod_cast rho_pos _
  obtain ⟨J,hJ⟩ := extend_pivot _ _ I hz (independent_joint z x y hx hy)
  have hu := joint_unit z x y (Sum.elim I J) hJ
  have h := shared_bound (display z) (tail x) (tail y) I J (rho X) (rho Y)
    (by positivity) (by positivity) hz
    (by rw [decompose z x hx]; exact display_bound x)
    (by rw [decompose z y hy]; exact display_bound y)
  have hh := (le_mul_of_one_le_right (abs_nonneg _) hu).trans h
  rw [he] at hh
  exact_mod_cast hh

end GroupOptimization.GeneralDeltaIP.Intersection
