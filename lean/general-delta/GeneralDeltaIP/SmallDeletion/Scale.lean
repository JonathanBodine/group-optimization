import GeneralDeltaChallenges.LiftBox

/-! # Scaling an integral right side into the unit box

After an integer dilation, every positive coordinate of the point
returned by BasicBox is at least the reciprocal of the factorial.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

/-- Dilate a small lift and extract the gap between zero and the first
positive coordinate, retaining the sum bound on the chosen set. -/
theorem BasicBox.scaled (box : BasicBox) {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ} (h : MaxMinors A d)
    (F S : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ) (q : ℕ)
    (hx : On F x) (hb : ∀ i, 0 ≤ x i ∧ (q : ℝ) * x i ≤ 1)
    (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ))) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      realMatrix A *ᵥ y = (q : ℝ) • (fun j ↦ (b j : ℝ)) ∧
      (∑ i ∈ S, y i) ≤ ∑ i ∈ S, (q : ℝ) * x i ∧
      ∀ i, y i ≠ 0 → 1 / (d.factorial : ℝ) ≤ y i := by
  have hs : On F ((q : ℝ) • x) := fun i hi ↦ by simp [hx i hi]
  have bounds (i) : 0 ≤ ((q : ℝ) • x) i ∧ ((q : ℝ) • x) i ≤ 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (hb i).1,(hb i).2⟩
  have cast : (fun j ↦ (((q : ℤ) • b) j : ℝ)) = (q : ℝ) • (fun j ↦ (b j : ℝ)) := by
    funext j
    simp
  obtain ⟨y,hy,hc,ha,hu,hd⟩ := box A h F S _ ((q : ℤ) • b) hs bounds
    (by rw [mulVec_smul,he,cast])
  refine ⟨y,hy,hc,ha.trans cast,hu,fun i hi ↦ ?_⟩
  have pos : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  obtain ⟨t,ht⟩ := hd i
  have hp : 0 < t := by
    exact_mod_cast (mul_pos pos (lt_of_le_of_ne (hc i).1 hi.symm)).trans_eq ht
  rw [div_le_iff₀ pos,mul_comm,ht]
  exact_mod_cast (show 1 ≤ t by omega)

/-- Halving a dilated box point gives a uniformly interior lift on its
positive support, with target multiplied by k. -/
theorem interior_of_box (box : BasicBox) {J : Type} [Fintype J] [DecidableEq J] {N d k : ℕ}
    {A : Matrix J (Fin N) ℤ} (h : MaxMinors A d)
    (F : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ)
    (hx : On F x) (hk : 0 < k) (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (2 * (k : ℝ)))
    (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ))) :
    ∃ (S : Finset (Fin N)) (y : Fin N → ℝ), S ⊆ F ∧ On S y ∧
      (∀ i ∈ S, 1 / (2 * (d.factorial : ℝ)) ≤ y i ∧ y i ≤ 1 / 2) ∧
      realMatrix A *ᵥ y = (k : ℝ) • (fun j ↦ (b j : ℝ)) := by
  have bounds (i) : 0 ≤ x i ∧ (↑(2*k) : ℝ) * x i ≤ 1 := by
    refine ⟨(hb i).1,?_⟩
    push_cast
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hb i).2
  obtain ⟨y,hy,hc,ha,_,gap⟩ := box.scaled h F ∅ x b (2*k) hx bounds he
  let S := F.filter fun i ↦ y i ≠ 0
  refine ⟨S,(1/2 : ℝ) • y,filter_subset _ _,?_,?_,?_⟩
  · intro i hi
    have hz : y i = 0 := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨by_contra fun h ↦ hn (hy i h),hn⟩)
    simp [hz]
  · intro i hi
    have hl := gap i (mem_filter.mp hi).2
    rw [Pi.smul_apply,smul_eq_mul]
    rw [show 1 / (2 * (d.factorial : ℝ)) = 1 / 2 * (1 / (d.factorial : ℝ)) by ring]
    constructor <;> linarith [(hc i).2]
  rw [mulVec_smul,ha,smul_smul]
  push_cast
  rw [show (1 / 2 : ℝ) * (2 * k) = k by ring]

end GroupOptimization.GeneralDeltaIP.Gain
