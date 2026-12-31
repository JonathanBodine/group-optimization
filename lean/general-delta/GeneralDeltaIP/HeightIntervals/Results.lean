import GeneralDeltaIP.HeightIntervals.Move

/-! # Truncating odd height functions toward zero

On either side of zero the floor operation respects integral upper
bounds on differences. Across zero both absolute values decrease.
The reading intervals of the unit box all contain zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Matrix

theorem truncate_neg (x : ℝ) : truncate (-x) = -truncate x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [truncate,not_le.mpr h,neg_nonneg.mpr h.le]
  · simp [h,truncate]
  simp [truncate,h.le,not_le.mpr h]

private theorem floor_diff {x y : ℝ} {k : ℤ} (h : x-y ≤ k) :
    (⌊x⌋ : ℝ) - ⌊y⌋ ≤ k := by
  have le := Int.floor_mono (show x ≤ y + k by linarith)
  rw [Int.floor_add_intCast] at le
  exact_mod_cast (show ⌊x⌋ - ⌊y⌋ ≤ k by omega)

theorem truncate_diff {x y : ℝ} {k : ℤ} (hk : 0 ≤ (k : ℝ)) (h : x-y ≤ k) :
    (truncate x : ℝ) - truncate y ≤ k := by
  unfold truncate
  split_ifs with hx hy hy
  · exact floor_diff h
  · rw [Int.cast_neg]
    linarith [Int.floor_le x,Int.floor_le (-y)]
  · have a : (0 : ℝ) ≤ ⌊-x⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ -x)
    have b : (0 : ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_nonneg.mpr hy
    rw [Int.cast_neg]
    linarith
  rw [Int.cast_neg,Int.cast_neg]
  linarith [floor_diff (k := k) (show -y - -x ≤ k by linarith)]

private theorem truncate_test {n : ℕ} (z : Fin n → ℤ) {x : Fin n → ℝ}
    (box : Inside 0 1 x) {a b : ℝ} (value : realGain z ⬝ᵥ x = a-b) :
    Achieves z (realGain 0) (realGain 1) ((truncate a : ℝ) - truncate b) := by
  obtain ⟨L,U,range⟩ := reading_interval z 0 1 (fun _ ↦ zero_le_one)
  have zero : (L : ℝ) ≤ 0 ∧ 0 ≤ (U : ℝ) := by
    refine (range 0).mp ⟨0,?_,by simp⟩
    intro i
    simp [realGain]
  have orig : Achieves z (realGain 0) (realGain 1) (a-b) := by
    refine ⟨x,fun i ↦ ?_,value⟩
    simpa [realGain] using box i
  obtain ⟨lo,hi⟩ := (range _).mp orig
  refine (range _).mpr ⟨?_,truncate_diff zero.2 hi⟩
  have low := truncate_diff (k := -L) (by push_cast; linarith [zero.1])
    (show b - a ≤ ((-L : ℤ) : ℝ) by push_cast; linarith)
  rw [Int.cast_neg] at low
  linarith

theorem truncateHeights : Truncate := by
  intro n D valid x p box real
  let q := fun v ↦ (truncate (p v) : ℝ)
  have odd : D.Odd q := by
    intro v
    simp [q,real.1 v,truncate_neg]
  have tests : D.Passes (realGain 0) (realGain 1) q :=
    fun j ↦ truncate_test (D.z j) box (a := p (D.left j)) (b := p (D.right j)) (real.2 j)
  obtain ⟨y,inside,eq⟩ := valid.lattice 0 1 q (fun _ ↦ zero_le_one) odd
    (fun _ ↦ ⟨_,rfl⟩) tests
  refine ⟨y,fun i ↦ ?_,eq⟩
  have bounds : 0 ≤ y i ∧ y i ≤ 1 := inside i
  omega

end GroupOptimization.GeneralDeltaIP.Terrain
