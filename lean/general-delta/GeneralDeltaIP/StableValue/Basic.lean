import GeneralDeltaChallenges.StableValue

/-! # The maximum independent set value is attained -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type}

theorem attained (G : Graph V) (A : Finset V) (w : V → ℤ) : ∃ S, Optimum G A w S := by
  have mem : alpha G A w ∈ (A.powerset.filter (Independent G)).image (fun S ↦ ∑ i ∈ S, w i) :=
    max'_mem _ _
  obtain ⟨S, hs, eq⟩ := mem_image.mp mem
  obtain ⟨sub, ind⟩ := mem_filter.mp hs
  exact ⟨S, mem_powerset.mp sub, ind, eq⟩

theorem le_alpha {G : Graph V} {A S : Finset V} {w : V → ℤ}
    (sub : S ⊆ A) (ind : Independent G S) : (∑ i ∈ S, w i) ≤ alpha G A w :=
  le_max' ((A.powerset.filter (Independent G)).image (fun U ↦ ∑ i ∈ U, w i)) _
    (mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr sub, ind⟩, rfl⟩)

theorem alpha_nonneg (G : Graph V) (A : Finset V) (w : V → ℤ) : 0 ≤ alpha G A w := by
  have empty : Independent G ∅ := fun _ h ↦ (notMem_empty _ h).elim
  simpa using le_alpha (w := w) (empty_subset A) empty

end GroupOptimization.GeneralDeltaIP.Stable
