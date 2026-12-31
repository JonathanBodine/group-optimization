import GeneralDeltaIP.WordOptimal.Maximum
import GeneralDeltaIP.WordEnergy.Basic

/-! # Minimizing squared gains at the maximum number of parts

This is the choice of partition in the splitting argument of
0fb6a692a7955117. The secondary objective is a nonnegative integer,
so its minimum exists without any bound on the gain coefficients.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem optimal_parts {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ) (z : Fin N → ℤ)
    (hz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0) (hne : z ≠ 0) :
    ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Maximum T z f ∧
      ∀ g : Fin m → Fin N → ℤ, Partition T z g →
        ∑ i, energy (readings W f i) ≤ ∑ i, energy (readings W g i) := by
  obtain ⟨m, f, hf⟩ := maximum_parts hz ht hne
  let P (e : ℤ) := ∃ g : Fin m → Fin N → ℤ, Partition T z g ∧
    e = ∑ i, energy (readings W g i)
  have lower : ∀ e, P e → 0 ≤ e := by
    rintro _ ⟨g, _, rfl⟩
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨_, ⟨g, hg, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := P)
    ⟨0, lower⟩ ⟨_, f, hf.toPartition, rfl⟩
  exact ⟨m, g, ⟨hg, hf.maximal⟩, fun u hu ↦ hmin _ ⟨u, hu, rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
