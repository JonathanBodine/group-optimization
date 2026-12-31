import GeneralDeltaIP.MarkedPartition.Results
import GeneralDeltaIP.TraceCircuit.Results

/-! # Bounding traces of binary words by a packing limit

Every part of a positive circuit partition is supported on the
original word. The packing limit therefore bounds the number of
parts, and each lifted part contributes at most one in absolute value.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h n e k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n} {F : Finset (Fin N)}

private theorem partition_bound (lim : PackLimit T F k) {x : Fin N → ℤ}
    (onF : On F x) (bin : ∀ i, x i = 0 ∨ x i = 1) {m : ℕ} {f : Fin m → Fin N → ℤ}
    (circ : ∀ j, PositiveCircuit T univ (f j)) (total : ∑ j, f j = x) : m ≤ k := by
  have sum (i) : ∑ j, f j i = x i := by rw [← Finset.sum_apply, total]
  have pos (j i) : 0 ≤ f j i :=
    ((circ j).1.2.1 i).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
  apply lim m f
  · intro j
    refine ⟨?_, (circ j).1.2⟩
    intro i hi
    have le : f j i ≤ ∑ a, f a i := single_le_sum (fun a _ ↦ pos a i) (mem_univ j)
    exact le_antisymm (le.trans_eq ((sum i).trans (onF i hi))) (pos j i)
  · intro i
    rw [sum i]
    exact (bin i).elim (fun e ↦ e.trans_le zero_le_one) Eq.le

/-- Any lift of a binary word on F is bounded coordinatewise by the
maximum allowed number of pairwise disjoint positive words on F. -/
theorem Coupled.word_bound (c : Coupled T E π) (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) (lim : PackLimit T F k) {x : Fin N → ℤ}
    (onF : On F x) (bin : ∀ i, x i = 0 ∨ x i = 1) (ker : T *ᵥ x = 0)
    {y : Fin n → ℝ} (hy : realMatrix E *ᵥ y = 0) (proj : y ∘ π = realGain x) :
    ∀ i, |y i| ≤ (k : ℝ) := by
  obtain ⟨m, f, circ, total⟩ := circuit_partition tu full bin ker
  have size := partition_bound lim onF bin circ total
  choose g hg lift small using fun j ↦ c.circuit (circ j)
  have eq : y = ∑ j, g j := by
    apply sub_eq_zero.mp
    apply c.faithful
    · rw [mulVec_sub, hy, mulVec_sum, sum_eq_zero (fun j _ ↦ hg j), sub_zero]
    · change y ∘ π - (∑ j, g j) ∘ π = 0
      rw [sub_eq_zero, proj, ← total]
      funext i
      have hi (j) : g j (π i) = (f j i : ℝ) := congrFun (lift j) i
      simp only [realGain, Function.comp_apply, Finset.sum_apply, hi, Int.cast_sum]
  intro i
  rw [eq, Finset.sum_apply]
  calc
    _ ≤ ∑ j, |g j i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, (1 : ℝ) := sum_le_sum fun j _ ↦ small j i
    _ = (m : ℝ) := by simp
    _ ≤ (k : ℝ) := by exact_mod_cast size

end GroupOptimization.GeneralDeltaIP.Gain
