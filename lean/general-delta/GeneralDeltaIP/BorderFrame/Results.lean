import GeneralDeltaChallenges.BorderFrame
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairUnits.Results
import GeneralDeltaIP.RepairChart.Results

/-! # Extending the indispensable pins to a chart using only terminals -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Relations Block PairRepair Strip Binary
open scoped Classical

theorem freeRows : FreeRows := by
  intro I _ U A D unique
  apply (onUnits U D).mpr
  intro i hi
  have live : ∃ x ∈ center U (D \ {i}), x i ≠ 0 := by
    by_contra! zero
    have eq : center U (D \ {i}) = center U D := by
      refine le_antisymm ?_ (cut_sub le_rfl Set.sdiff_subset)
      intro x hx
      obtain ⟨mem, pin⟩ := mem_cut.mp hx
      refine mem_cut.mpr ⟨mem, ?_⟩
      intro j hj
      by_cases e : j = i
      · exact e.symm ▸ zero x hx
      exact pin _ ⟨hj, e⟩
    have same := unique.2 (D \ {i}) (Set.sdiff_subset.trans unique.1) (by rw [response, eq]; rfl)
    have hit : i ∈ D \ {i} := same.symm ▸ hi
    exact hit.2 rfl
  obtain ⟨x, hx, nz⟩ := live
  obtain ⟨mem, pin⟩ := mem_cut.mp hx
  refine ⟨x, mem, fun j hj ↦ ?_⟩
  by_cases e : j = i
  · rw [ite_eq_left e, e]
    exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ nz
  rw [ite_eq_right e]
  exact pin _ ⟨hj, e⟩

theorem seesTerminals : SeesTerminals := by
  intro I U A D unique x hx zero
  funext i
  change x i = 0
  by_contra nz
  have one := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ nz
  have fresh : i ∉ D := fun h ↦ nz (zero i (.inl h))
  have off : i ∉ A := fun h ↦ nz (zero i (.inr h))
  have eq : response U (insert i D) A = response U D A := by
    refine le_antisymm (project_mono (cut_sub le_rfl (Set.subset_insert _ _)) A) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨mem, pin⟩ := mem_cut.mp hy
    refine ⟨y - y i • x, mem_cut.mpr ⟨U.sub_mem mem (U.smul_mem _ hx), ?_⟩, ?_⟩
    · rintro j (rfl | hj)
      · simp [one]
      simp [pin j hj, zero j (.inl hj)]
    funext j
    simp [zero j.val (.inr j.property)]
  have same := unique.2 (insert i D) (Set.insert_subset off unique.1) eq
  exact fresh (same ▸ Set.mem_insert i D)

theorem findFrame : FindFrame := by
  intro I _ U A D unique
  obtain ⟨B, sub, _, basis⟩ := thinList U D A (freeRows U A D unique) (seesTerminals U A D unique)
  choose! v mem unit using (onUnits U (D ∪ B)).mp basis.2
  exact ⟨B, v, Set.disjoint_left.mpr (fun _ h ↦ unique.1 h), sub, basis,
    fun i hi ↦ ⟨mem i hi, unit i hi⟩⟩

end GroupOptimization.GeneralDeltaIP.Border
