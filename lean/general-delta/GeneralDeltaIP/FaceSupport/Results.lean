import GeneralDeltaChallenges.GainHull
import GeneralDeltaIP.WordVertex.Results

/-! # A support bound from two residue sites

Perturb the interior point by the difference of the two word lifts.
The coordinate margins keep the perturbation in the same face of the
unit box. Rounding there preserves the outside zeros and can only
increase the chosen linear objective.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r d Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
  {x : Fin N → ℝ} {u w : Fin r → ℝ}

private theorem site_lift (hu : u ∈ sites T W F Q) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
      realMatrix T *ᵥ y = 0 ∧ realMatrix W *ᵥ y = u := by
  obtain ⟨p,⟨z,hz,hb,ht,hw⟩,rfl⟩ := hu
  have cast {k : ℕ} (A : Matrix (Fin k) (Fin N) ℤ) :
      realMatrix A *ᵥ realGain z = realGain (A *ᵥ z) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A z j).symm
  refine ⟨realGain z, fun j hj ↦ by simp [realGain,hz j hj],?_,?_,?_⟩
  · intro j
    rcases hb j with eq | eq <;> simp [realGain,eq]
  · rw [cast,ht]
    ext
    simp [realGain]
  rw [cast,hw]

private theorem perturb_bound {x y z : ℝ}
    (hx : 1 / (2 * (d.factorial : ℝ)) ≤ x ∧ x ≤ 1 / 2)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ x + 2 * fraction d * (y - z) ∧ x + 2 * fraction d * (y - z) ≤ 1 := by
  have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have eq : 2 * fraction d = 1 / (2 * (d.factorial : ℝ)) := by unfold fraction; ring
  have le : 2 * fraction d ≤ 1 / 2 := by
    rw [eq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have pos : 0 ≤ 2 * fraction d := by rw [eq]; positivity
  have lo := mul_le_mul_of_nonneg_left (show -1 ≤ y - z by linarith) pos
  have hi := mul_le_mul_of_nonneg_left (show y - z ≤ 1 by linarith) pos
  constructor <;> linarith

/-- A word on F attains at least the value of the perturbed lift. The
returned gain need not be divisible by Q. -/
theorem face_support (s : BoundedStack T W d) (hx : InFace T F d x)
    (hu : u ∈ sites T W F Q) (hw : w ∈ sites T W F Q) (c : Fin r → ℝ) :
    ∃ v : Fin r → ℤ, WordGain T W F v ∧
      c ⬝ᵥ (realMatrix W *ᵥ x) + 2 * fraction d * (c ⬝ᵥ u - c ⬝ᵥ w) ≤ c ⬝ᵥ realGain v := by
  obtain ⟨y,hy,by',ty,wy⟩ := site_lift hu
  obtain ⟨z,hz,bz,tz,wz⟩ := site_lift hw
  let p := x + (2 * fraction d) • (y - z)
  have off : On F p := fun j hj ↦ by simp [p,hx.1 j hj,hy j hj,hz j hj]
  have box (j) : 0 ≤ p j ∧ p j ≤ 1 := by
    by_cases hj : j ∈ F
    · exact perturb_bound (hx.2.1 j hj) (by' j) (bz j)
    simp [off j hj]
  have kernel : realMatrix T *ᵥ p = 0 := by
    unfold p
    rw [mulVec_add,mulVec_smul,mulVec_sub,hx.2.2,ty,tz]
    simp
  obtain ⟨a,ba,ta,hc,ha⟩ := tu_word s.tu s.full p (c ᵥ* realMatrix W) box kernel
  refine ⟨W *ᵥ a,⟨a,fun j hj ↦ (ha j).1 (off j hj),ba,ta,rfl⟩,?_⟩
  have cast : realMatrix W *ᵥ realGain a = realGain (W *ᵥ a) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec W a j).symm
  unfold p at hc
  rw [← dotProduct_mulVec, ← dotProduct_mulVec,cast,mulVec_add,mulVec_smul,
    mulVec_sub,wy,wz,dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul] at hc
  exact hc

end GroupOptimization.GeneralDeltaIP.Gain
