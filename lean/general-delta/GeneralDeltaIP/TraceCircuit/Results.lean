import GeneralDeltaChallenges.Coupled
import GeneralDeltaIP.BoxRound.Results

/-! # Lifting a positive circuit through a coupled kernel

Scale a lift to make one auxiliary coordinate have absolute value one.
TU rounding then keeps the lift nonzero. Its projection is a subword
of the original circuit, so minimality and faithfulness recover the lift.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h n e : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n}

/-- Strict rounding error preserves zeros and sends the unit interval
to a binary value. -/
private theorem round_bit {v : ℝ} {a : ℤ} (lo : 0 ≤ v) (hi : v ≤ 1)
    (near : |v - (a : ℝ)| < 1) : (a = 0 ∨ a = 1) ∧ (v = 0 → a = 0) := by
  rw [abs_lt] at near
  have lower : -1 < a := by exact_mod_cast (show -1 < (a : ℝ) by linarith)
  have upper : a < 2 := by exact_mod_cast (show (a : ℝ) < 2 by linarith)
  refine ⟨by omega, fun hv ↦ ?_⟩
  have : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
  omega

/-- A nonzero rounded lift of a contracted circuit has the original
projection, since the positive support cannot shrink. -/
private theorem projection (c : Coupled T E π) {x : Fin N → ℤ}
    (hx : PositiveCircuit T univ x) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {z : Fin n → ℤ} (hz : realMatrix E *ᵥ realGain z = 0) (nz : realGain z ≠ 0)
    (near : ∀ i, |t * (x i : ℝ) - (z (π i) : ℝ)| < 1) :
    realGain z ∘ π = realGain x := by
  have bit (i) : (z (π i) = 0 ∨ z (π i) = 1) ∧ (x i = 0 → z (π i) = 0) := by
    have box : 0 ≤ t * (x i : ℝ) ∧ t * (x i : ℝ) ≤ 1 := by
      rcases hx.1.2.1 i with h | h <;> simp [h, ht, ht']
    obtain ⟨bin, pin⟩ := round_bit box.1 box.2 (near i)
    exact ⟨bin, fun h ↦ pin (by simp [h])⟩
  have pos (i) : 0 ≤ (realGain z ∘ π) i := by
    rcases (bit i).1 with h | h <;> simp [realGain, h]
  have zeros (i) (hi : x i = 0) : (realGain z ∘ π) i = 0 := by
    simp [realGain, (bit i).2 hi]
  have back := hx.2 _ pos (fun h ↦ nz (c.faithful _ hz h)) (c.down _ hz) zeros
  funext i
  rcases (bit i).1 with h | h
  · have hi := back i (by simp [realGain, h])
    simp [realGain, h, hi]
  · have hi := (hx.1.2.1 i).resolve_left (fun he ↦ zero_ne_one (((bit i).2 he).symm.trans h))
    simp [realGain, h, hi]

/-- The unique lift of a positive circuit has absolute value at most
one on every coordinate, including those outside the projection. -/
theorem Coupled.circuit (c : Coupled T E π) {x : Fin N → ℤ}
    (hx : PositiveCircuit T univ x) :
    ∃ y : Fin n → ℝ, realMatrix E *ᵥ y = 0 ∧ y ∘ π = realGain x ∧ ∀ i, |y i| ≤ 1 := by
  have ker : realMatrix T *ᵥ realGain x = 0 := by
    rw [real_image, hx.1.2.2.1]
    ext
    simp [realGain]
  obtain ⟨y, hy, lift⟩ := c.up _ ker
  refine ⟨y, hy, lift, fun i ↦ ?_⟩
  by_contra! big
  let t := |y i|⁻¹
  have hp : 0 < |y i| := zero_lt_one.trans big
  have ht : 0 < t := inv_pos.mpr hp
  have small : t ≤ 1 := (inv_le_one_of_one_le₀ big.le)
  have unit : |(t • y) i| = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht, inv_mul_cancel₀ hp.ne']
  obtain ⟨z, hz, near⟩ := round_kernel c.tu c.full (t • y) (by rw [mulVec_smul, hy, smul_zero])
  have realKer : realMatrix E *ᵥ realGain z = 0 := by
    rw [real_image, hz]
    ext
    simp [realGain]
  have nz : realGain z ≠ 0 := by
    intro eq
    have hi : (z i : ℝ) = 0 := congrFun eq i
    have close := near i
    rw [hi, sub_zero, unit] at close
    exact lt_irrefl _ close
  have proj := projection c hx ht.le small realKer nz (fun j ↦ by
    have hj : y (π j) = (x j : ℝ) := congrFun lift j
    simpa [hj] using near (π j))
  have eq : y = realGain z := by
    apply sub_eq_zero.mp
    apply c.faithful
    · rw [mulVec_sub, hy, realKer, sub_self]
    · change y ∘ π - realGain z ∘ π = 0
      rw [lift, proj, sub_self]
  have upper : |(z i : ℝ)| < 2 := by
    linarith [abs_sub_abs_le_abs_sub (z i : ℝ) ((t • y) i),
      abs_sub_comm ((t • y) i) (z i : ℝ), near i]
  have upperInt : |z i| < 2 := by exact_mod_cast upper
  rw [eq] at big
  have lowerInt : 1 < |z i| := by
    unfold realGain at big
    exact_mod_cast big
  omega

end GroupOptimization.GeneralDeltaIP.Gain
