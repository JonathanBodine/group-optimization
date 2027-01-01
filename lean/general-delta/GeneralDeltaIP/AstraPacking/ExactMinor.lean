import GeneralDeltaChallenges.AstraPackingMarked
import GeneralDeltaIP.AbsoluteBasic.Results
import GeneralDeltaIP.BasicLift.Results

/-! # Keeping the pivot determinant in the absolute-value preimage -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Marks
variable {p d : ℕ} {w : ℝ} {a : Fin r → ℤ} {c z q : Fin N → ℤ}

open private off_support from GeneralDeltaIP.BasicLift.Results

theorem preimage {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J (Fin N) ℤ} (minor : MaxMinors A d) (x c : Fin N → ℝ) (b : J → ℤ)
    (hc : ∀ i, 0 ≤ c i) (pos : ∀ i, 0 ≤ x i) (hx : realMatrix A *ᵥ x = fun j ↦ (b j : ℝ)) :
    ∃ (z : Fin N → ℤ) (m : ℕ), 0 < m ∧ m ≤ d ∧ 0 ≤ z ∧ A *ᵥ z = (m : ℤ) • b ∧
      c ⬝ᵥ realGain z ≤ d * (c ⬝ᵥ x) := by
  obtain ⟨y,he,sign,price,ind⟩ := abs_basic A x c hc
  have eq := he.trans hx
  have non (i) := (sign i).1 (pos i)
  let F := univ.filter (fun i ↦ y i ≠ 0)
  have on : On F y := fun i hi ↦ by simpa [F] using hi
  obtain ⟨I,hI,outside⟩ := BasicLift.pivot minor F
  let D := A.submatrix id I
  let m := D.det.natAbs
  have n : 0 < m := Int.natAbs_pos.mpr hI
  have le : m ≤ d := minor.bound _
  obtain ⟨k,hk⟩ := show D.det ∣ (m : ℤ) from Int.dvd_natCast.mpr (dvd_refl _)
  let v := k • (D.adjugate *ᵥ b)
  have hv : D *ᵥ v = (m : ℤ) • b := by
    unfold v
    rw [mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec,
      one_mulVec,hk,mul_comm,mul_smul]
  let z : Fin N → ℤ := ∑ i, Pi.single (I i) (v i)
  have ker : A *ᵥ z = (m : ℤ) • b := by
    unfold z
    rw [← hv,mulVec_sum]
    simp_rw [mulVec_single]
    funext j
    rw [Finset.sum_apply]
    rfl
  have vanish (j) (hj : y j = 0) : z j = 0 := by
    unfold z
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hji : j = I i
    · subst j
      have hz : (D.adjugate *ᵥ b) i = 0 := off_support on eq (outside i (by simp [F,hj]))
      simp [v,hz]
    exact Pi.single_eq_of_ne hji _
  have hz : realMatrix A *ᵥ realGain z = (m : ℝ) • (fun j ↦ (b j : ℝ)) := by
    funext j
    refine ((Int.castRingHom ℝ).map_mulVec A z j).symm.trans ?_
    simp [ker]
  have real : realGain z = (m : ℝ) • y := by
    apply sub_eq_zero.mp
    apply ind
    · exact fun j hj ↦ by simp [realGain,hj,vanish j hj]
    rw [mulVec_sub,mulVec_smul,eq,hz,sub_self]
  refine ⟨z,m,n,le,fun i ↦ ?_,ker,?_⟩
  · have h : (0:ℝ) ≤ z i := by
      change 0 ≤ realGain z i
      rw [real]
      exact mul_nonneg (by positivity) (non i)
    exact_mod_cast h
  simp only [abs_of_nonneg (non _),abs_of_nonneg (pos _)] at price
  rw [real,dotProduct_smul,smul_eq_mul]
  exact mul_le_mul (by exact_mod_cast le) price
    (sum_nonneg fun i _ ↦ mul_nonneg (hc i) (non i)) (by positivity)

end Marks
end GroupOptimization.GeneralDeltaIP.AstraPacking