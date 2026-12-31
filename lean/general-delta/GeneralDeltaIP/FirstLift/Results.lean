import GeneralDeltaChallenges.LiftInduction
import GeneralDeltaIP.WordVertex.Results
import GeneralDeltaIP.GainSteps.Results
import GeneralDeltaIP.SingleGain.Results

/-!
# Small lifts with one gain row

Double the fractional point and round it to a binary kernel word without
decreasing its signed gain. The doubled target leaves room to extract
the exact original weight in lots of size d!.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin 1) (Fin N) ℤ}

/-- The Bézout coefficient gives the sign of the objective. In one dimension
it also recovers the entire gain from the objective value. -/
private theorem double_word (s : BoundedStack T W d) (x : Fin N → ℝ)
    (a q : Fin 1 → ℤ) (j : ℕ) (ha : q ⬝ᵥ a = 1)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2) (ht : realMatrix T *ᵥ x = 0)
    (hw : realMatrix W *ᵥ x = (j : ℝ) • realGain a) :
    ∃ (z : Fin N → ℤ) (n : ℕ), (∀ i, z i = 0 ∨ z i = 1) ∧
      T *ᵥ z = 0 ∧ W *ᵥ z = (n : ℤ) • a ∧ 2 * j ≤ n := by
  have bin (i) : 0 ≤ ((2 : ℝ) • x) i ∧ ((2 : ℝ) • x) i ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith [(box i).1, (box i).2]
  obtain ⟨z, hz, htz, obj, _⟩ := tu_word s.tu s.full ((2 : ℝ) • x)
    ((q 0 : ℝ) • realMatrix W 0) bin (by rw [mulVec_smul, ht, smul_zero])
  have qa : q 0 * a 0 = 1 := by simpa [dotProduct] using ha
  have qa' : (q 0 : ℝ) * (a 0 : ℝ) = 1 := by exact_mod_cast qa
  have val : (realMatrix W 0) ⬝ᵥ x = (j : ℝ) * (a 0 : ℝ) := congrFun hw 0
  have cast : (realMatrix W 0) ⬝ᵥ realGain z = ((W *ᵥ z) 0 : ℝ) :=
    ((Int.castRingHom ℝ).map_mulVec W z 0).symm
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, val, cast] at obj
  have ge : (2 : ℤ) * j ≤ q 0 * (W *ᵥ z) 0 := by
    rw [mul_left_comm (q 0 : ℝ) (j : ℝ), qa', mul_one] at obj
    exact_mod_cast obj
  refine ⟨z, (q 0 * (W *ᵥ z) 0).toNat, hz, htz, ?_, by omega⟩
  funext i
  rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg (by omega),
    mul_comm (q 0), mul_assoc, qa, mul_one]

theorem firstLift : FirstLift := by
  intro d hd
  let L := d * d.factorial
  refine ⟨1 / 2, L, by norm_num, Nat.mul_pos hd (Nat.factorial_pos _), ?_⟩
  intro N h r T W hr s x p box ht hw
  by_cases hp : p = 0
  · exact ⟨0, fun _ ↦ Or.inl rfl, mulVec_zero _, by simp [hp]⟩
  have one : r = 1 := by
    by_contra ne
    obtain rfl : r = 0 := by omega
    exact hp (Subsingleton.elim _ _)
  subst r
  obtain ⟨a, q, m, hm, ha, rfl⟩ := primitive_gain p hp
  have gain : realMatrix W *ᵥ x = ((L * m : ℕ) : ℝ) • realGain a := by
    rw [hw]
    ext i
    simp [realGain, mul_assoc]
  obtain ⟨z, n, hz, htz, hwz, ge⟩ := double_word s x a q _ ha box ht gain
  have split := singleGain T W s.tu s.full s.bound
  have div : d.factorial ∣ L * m := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ d) m
  have large : d * d.factorial + L * m ≤ n := by
    have := Nat.le_mul_of_pos_right L hm
    change L + L * m ≤ n
    omega
  obtain ⟨y, hty, hwy, hbox⟩ := split.advance hd z a q n (L * m) htz ha hwz div large
  refine ⟨y, fun i ↦ ?_, hty, by rw [hwy, Nat.cast_mul, mul_smul]⟩
  have := hbox i
  have := hz i
  omega

end GroupOptimization.GeneralDeltaIP.Gain
