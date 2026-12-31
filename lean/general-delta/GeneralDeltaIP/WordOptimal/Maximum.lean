import GeneralDeltaChallenges.WordParts

/-! # The largest attainable number of nonempty kernel parts -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

/-- Each nonempty binary part contributes at least one to the total
coordinate sum. The ambient kernel may have any rank. -/
theorem Partition.count_le (hf : Partition T z f) : m ≤ (∑ j, z j).toNat := by
  have one (i : Fin m) : 1 ≤ ∑ j, f i j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hf.nonempty i)
    have he : f i j = 1 := (hf.binary i j).resolve_left hj
    rw [← he]
    exact single_le_sum (f := f i) (fun k _ ↦ by have := hf.binary i k; omega) (mem_univ j)
  have bound : (m : ℤ) ≤ ∑ j, z j := by
    calc
      _ ≤ ∑ i, ∑ j, f i j := by simpa using sum_le_sum (s := univ) (fun i _ ↦ one i)
      _ = ∑ j, ∑ i, f i j := Finset.sum_comm
      _ = ∑ j, z j := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← hf.total, Finset.sum_apply]
  omega

theorem maximum_parts (hz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0) (hne : z ≠ 0) :
    ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Maximum T z f := by
  classical
  let P (m : ℕ) := ∃ f : Fin m → Fin N → ℤ, Partition T z f
  have bound {m : ℕ} (hp : P m) : m ≤ (∑ j, z j).toNat := by
    obtain ⟨_, hf⟩ := hp
    exact hf.count_le
  have start : P 1 := ⟨fun _ ↦ z, fun _ ↦ hz, fun _ ↦ ht, fun _ ↦ hne, by simp⟩
  obtain ⟨f, hf⟩ := Nat.findGreatest_spec (bound start) start
  refine ⟨_, f, hf, ?_⟩
  intro t g hg
  exact Nat.le_findGreatest hg.count_le (show P t from ⟨g, hg⟩)

end GroupOptimization.GeneralDeltaIP.Gain
