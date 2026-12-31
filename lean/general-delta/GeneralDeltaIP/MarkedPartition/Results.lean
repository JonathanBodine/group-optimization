import GeneralDeltaIP.PositiveCircuit.Results
import GeneralDeltaIP.MarkedShort.Results

/-!
# Discarding circuits to reach a prescribed modulus

Decompose a binary kernel vector into positive circuits by removing
one circuit at a time. Matching the total residue with a small subfamily
then leaves a binary vector whose gain is zero modulo M.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r M : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem binary_sub {x : Fin N → ℤ} (bin : ∀ i, x i = 0 ∨ x i = 1)
    {y : Fin N → ℤ} (pos : 0 ≤ y) (le : y ≤ x) :
    ∀ i, (x - y) i = 0 ∨ (x - y) i = 1 := by
  intro i
  have hi : 0 ≤ y i := pos i
  have bound : y i ≤ x i := le i
  have bit := bin i
  rw [Pi.sub_apply]
  omega

theorem circuit_partition (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    {x : Fin N → ℤ} (bin : ∀ i, x i = 0 ∨ x i = 1) (ht : T *ᵥ x = 0) :
    ∃ m : ℕ, ∃ f : Fin m → Fin N → ℤ,
      (∀ j, PositiveCircuit T univ (f j)) ∧ (∑ j, f j) = x := by
  induction hn : (∑ i, x i).toNat using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases nz : x = 0
    · exact ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp [nz]⟩
    have word : PositiveWord T univ x := ⟨fun i hi ↦ (hi (mem_univ i)).elim, bin, ht, nz⟩
    obtain ⟨y, hy, le⟩ := positive_subcircuit tu full word
    have pos : 0 ≤ y := fun i ↦ (hy.1.2.1 i).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
    have ker : T *ᵥ (x - y) = 0 := by rw [mulVec_sub, ht, hy.1.2.2.1, sub_zero]
    have smaller : (∑ i, (x - y) i).toNat < n := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hy.1.2.2.2
      have sum : 0 < ∑ i, y i :=
        sum_pos' (fun i _ ↦ pos i) ⟨j, mem_univ j, lt_of_le_of_ne (pos j) (Ne.symm hj)⟩
      have lim : ∑ i, y i ≤ ∑ i, x i := sum_le_sum fun i _ ↦ le i
      simp only [Pi.sub_apply, sum_sub_distrib]
      omega
    obtain ⟨m, f, circ, total⟩ := ih _ smaller (binary_sub bin pos le) ker rfl
    refine ⟨m + 1, Fin.cons y f, ?_, by simp [Fin.sum_univ_succ, total]⟩
    intro j
    cases j using Fin.cases with
    | zero => simpa using hy
    | succ j => simpa using circ j

theorem discard_circuits (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    {x : Fin N → ℤ} (bin : ∀ i, x i = 0 ∨ x i = 1) (ht : T *ᵥ x = 0)
    (W : Matrix (Fin r) (Fin N) ℤ) (hM : 0 < M) :
    ∃ (z : Fin N → ℤ) (m : ℕ) (f : Fin m → Fin N → ℤ) (s : Finset (Fin m)),
      (∀ i, z i = 0 ∨ z i = 1) ∧ T *ᵥ z = 0 ∧ (∀ i, (M : ℤ) ∣ (W *ᵥ z) i) ∧
        s.card ≤ M^r ∧ (∀ j, PositiveCircuit T univ (f j)) ∧ z = x - ∑ j ∈ s, f j := by
  obtain ⟨m, f, circ, total⟩ := circuit_partition tu full bin ht
  have : NeZero M := ⟨hM.ne'⟩
  let L : (Fin N → ℤ) →+ (Fin r → ZMod M) :=
    { toFun := fun y i ↦ ((W *ᵥ y) i : ZMod M)
      map_zero' := by ext; simp
      map_add' := by intro y z; ext; simp [mulVec_add] }
  obtain ⟨s, size, res⟩ := short_remainder f L
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at size
  rw [total] at res
  refine ⟨x - ∑ j ∈ s, f j, m, f, s, ?_, ?_, ?_, size, circ, rfl⟩
  · have pos (j) : 0 ≤ f j :=
      fun i ↦ ((circ j).1.2.1 i).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
    exact binary_sub bin (sum_nonneg fun j _ ↦ pos j)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ s) fun j _ _ ↦ pos j).trans_eq total)
  · rw [mulVec_sub, mulVec_sum, ht, sum_eq_zero (fun j _ ↦ (circ j).1.2.2.1), sub_zero]
  · have hz : L (x - ∑ j ∈ s, f j) = 0 := by rw [map_sub, res, sub_self]
    exact fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (congrFun hz i)

end GroupOptimization.GeneralDeltaIP.Gain
