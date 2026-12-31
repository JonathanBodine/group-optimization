import GeneralDeltaIP.PositiveCircuit.Results

/-!
# Extracting a positive circuit with a nonzero residue

Each nonzero nonnegative integral kernel vector contains a positive
circuit. If the circuit has divisible weight, removing it preserves
the nonzero residue and strictly decreases the coordinate sum.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem extract_circuit (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) {x : Fin N → ℤ}
    (pos : 0 ≤ x) (hx : T *ᵥ x = 0) (nz : x ≠ 0) :
    ∃ y, PositiveCircuit T univ y ∧ y ≤ x := by
  have cast : realMatrix T *ᵥ realGain x = realGain (T *ᵥ x) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec T x i).symm
  have ne : realGain x ≠ 0 := by simpa [realGain, funext_iff] using nz
  have nonneg (i) : 0 ≤ realGain x i := by
    change 0 ≤ (x i : ℝ)
    exact_mod_cast (show 0 ≤ x i from pos i)
  obtain ⟨w, bin, ker, hn, pins⟩ := positive_subword tu full (realGain x) nonneg ne
    (by rw [cast, hx]; ext; simp [realGain])
  have word : PositiveWord T univ w := ⟨fun i hi ↦ (hi (mem_univ i)).elim, bin, ker, hn⟩
  obtain ⟨y, hy, le⟩ := positive_subcircuit tu full word
  refine ⟨y, hy, le.trans ?_⟩
  intro i
  have hi : 0 ≤ x i := pos i
  rcases hi.eq_or_lt with he | hp
  · rw [pins i (by simp [realGain, ← he])]
    exact hi
  exact (bin i).elim (fun e ↦ e.trans_le hi) (fun e ↦ e.trans_le (show 1 ≤ x i by omega))

theorem marked_subcircuit (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) (a : Fin N → ℤ) (p : ℕ)
    (x : Fin N → ℤ) (pos : 0 ≤ x) (hx : T *ᵥ x = 0) (mark : ¬ ((p : ℤ) ∣ a ⬝ᵥ x)) :
    ∃ y, PositiveCircuit T univ y ∧ ¬ ((p : ℤ) ∣ a ⬝ᵥ y) ∧ y ≤ x := by
  induction hn : (∑ i, x i).toNat using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have nz : x ≠ 0 := by
      intro he
      exact mark (by rw [he, dotProduct_zero]; exact dvd_zero _)
    obtain ⟨y, hy, le⟩ := extract_circuit tu full pos hx nz
    by_cases hd : (p : ℤ) ∣ a ⬝ᵥ y
    · have hrem : ¬ ((p : ℤ) ∣ a ⬝ᵥ (x - y)) := by
        intro h
        have := dvd_add h hd
        rw [dotProduct_sub, sub_add_cancel] at this
        exact mark this
      have ker : T *ᵥ (x - y) = 0 := by rw [mulVec_sub, hx, hy.1.2.2.1, sub_zero]
      have yp : 0 ≤ y := fun i ↦ (hy.1.2.1 i).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
      have smaller : (∑ i, (x - y) i).toNat < n := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hy.1.2.2.2
        have sum : 0 < ∑ i, y i :=
          sum_pos' (fun i _ ↦ yp i) ⟨j, mem_univ j, lt_of_le_of_ne (yp j) (Ne.symm hj)⟩
        have lim : ∑ i, y i ≤ ∑ i, x i := sum_le_sum fun i _ ↦ le i
        simp only [Pi.sub_apply, sum_sub_distrib]
        omega
      obtain ⟨z, hz, hm, hle⟩ := ih _ smaller (x - y) (sub_nonneg.mpr le) ker hrem rfl
      exact ⟨z, hz, hm, hle.trans (sub_le_self _ yp)⟩
    · exact ⟨y, hy, hd, le⟩

end GroupOptimization.GeneralDeltaIP.Gain
