import GeneralDeltaIP.CutEquivalence.Results
import GeneralDeltaIP.Batching.Lots

/-!
# Conformal steps of prescribed weight

Select lots of weight B! among the pieces of a conformal splitting.
The selected pieces and the leftover pieces both respect the original
signs, so the prescribed step stays in the coordinate box.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

/-- Select a prescribed multiple of the primitive gain, leaving room for batching. -/
theorem Splits.advance (split : Splits T W B) (hB : 0 < B)
    (u : Fin N → ℤ) (p q : Fin r → ℤ) (n j : ℕ)
    (ht : T *ᵥ u = 0) (hp : q ⬝ᵥ p = 1) (hw : W *ᵥ u = (n : ℤ) • p)
    (div : B.factorial ∣ j) (large : B * B.factorial + j ≤ n) :
    ∃ v : Fin N → ℤ, T *ᵥ v = 0 ∧ W *ᵥ v = (j : ℤ) • p ∧
      ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i) := by
  have hn : 0 < n := (Nat.mul_pos hB (Nat.factorial_pos B)).trans_le
    ((Nat.le_add_right _ _).trans large)
  have ne : W *ᵥ u ≠ 0 := by
    intro e
    have eq := congrArg (fun y ↦ q ⬝ᵥ y) (hw.symm.trans e)
    simp only [dotProduct_smul, hp, smul_eq_mul, mul_one, dotProduct_zero] at eq
    omega
  obtain ⟨a, b, k, v, w, ha, hs, ok⟩ := split u ht ne
  have gain (s : Finset (Fin k)) :
      W *ᵥ (∑ i ∈ s, v i) = ((∑ i ∈ s, w i : ℕ) : ℤ) • a := by
    rw [mulVec_sum, Nat.cast_sum, sum_smul]
    exact sum_congr rfl fun i _ ↦ (ok i).2.1
  have total := gain univ
  rw [hs, hw] at total
  obtain ⟨weight, rfl⟩ := primitive_gain_unique hn hp ha total
  obtain ⟨m, hm⟩ := div
  rw [Nat.mul_comm] at hm
  obtain ⟨s, sub, size⟩ := lots univ w hB (fun i _ ↦ (ok i).2.2.1) m
    (by rw [← weight, ← hm]; exact large)
  refine ⟨∑ i ∈ s, v i, ?_, by rw [gain, size, ← hm], ?_⟩
  · rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ (ok i).1
  intro i
  have sum := congrFun ((sum_sdiff (f := v) sub).trans hs) i
  rw [Pi.add_apply] at sum
  rcases le_total 0 (u i) with hi | hi
  · have pos (t : Finset (Fin k)) : 0 ≤ (∑ j ∈ t, v j) i := by
      rw [Finset.sum_apply]
      exact sum_nonneg fun j _ ↦ ((ok j).2.2.2 i).1 hi
    exact ⟨(min_le_left _ _).trans (pos s),
      (le_add_of_nonneg_left (pos _)).trans (sum.le.trans (le_max_right _ _))⟩
  · have neg (t : Finset (Fin k)) : (∑ j ∈ t, v j) i ≤ 0 := by
      rw [Finset.sum_apply]
      exact sum_nonpos fun j _ ↦ ((ok j).2.2.2 i).2 hi
    exact ⟨(min_le_right _ _).trans (sum.ge.trans (add_le_of_nonpos_left (neg _))),
      (neg s).trans (le_max_left _ _)⟩

/-- Absorb the content of a nonprimitive direction into both weights.
The zero direction admits the zero step. -/
theorem Splits.advance_multiple (split : Splits T W B) (hB : 0 < B)
    (u : Fin N → ℤ) (p : Fin r → ℤ) (n j : ℕ)
    (ht : T *ᵥ u = 0) (hw : W *ᵥ u = (n : ℤ) • p)
    (div : B.factorial ∣ j) (large : B * B.factorial + j ≤ n) :
    ∃ v : Fin N → ℤ, T *ᵥ v = 0 ∧ W *ᵥ v = (j : ℤ) • p ∧
      ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i) := by
  by_cases hz : p = 0
  · exact ⟨0, mulVec_zero _, by simp [hz], fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩⟩
  obtain ⟨a, q, m, hm, ha, rfl⟩ := primitive_gain p hz
  rw [← mul_smul, ← Nat.cast_mul] at hw ⊢
  apply split.advance hB u a q (n * m) (j * m) ht ha hw (dvd_mul_of_dvd_left div m)
  have bound := Nat.mul_le_mul_right m large
  rw [Nat.add_mul] at bound
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hm) _).trans bound

end GroupOptimization.GeneralDeltaIP.Gain
