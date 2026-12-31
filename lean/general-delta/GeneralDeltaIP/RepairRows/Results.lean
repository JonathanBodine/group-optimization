import GeneralDeltaChallenges.RepairRows
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairUnits.Results
import GeneralDeltaIP.RepairChart.Results

/-! # Sections supported on selected identity rows -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Finset
open scoped Classical

/-- The selected rows generate exactly the section obtained by pinning
the other identity coordinates. -/
theorem rowsSection : RowsSection := by
  intro I _ U D f idRows R sub
  have incl : rows f R ≤ center U (D \ R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨mem, unit⟩ := idRows.2 i (sub hi)
    refine mem_cut.mpr ⟨mem, fun j hj ↦ ?_⟩
    have ne : j ≠ i := fun eq ↦ hj.2 (eq.symm ▸ hi)
    exact (unit j hj.1).trans (ite_eq_right ne)
  have detect : sees (center U (D \ R)) R := by
    intro x hx zero
    obtain ⟨mem, pin⟩ := mem_cut.mp hx
    apply idRows.1.1 x mem
    intro i hi
    by_cases active : i ∈ R
    · exact zero i active
    exact pin i ⟨hi, active⟩
  have free : onto (rows f R) R := by
    apply (onUnits _ _).mpr
    intro i hi
    exact ⟨f i, Submodule.subset_span ⟨i, hi, rfl⟩,
      fun j hj ↦ (idRows.2 i (sub hi)).2 j (sub hj)⟩
  refine ⟨le_antisymm incl ?_, ⟨detect.restrict incl, free⟩,
    ((rankRules _ _).1.mp (detect.restrict incl)).symm.trans ((rankRules _ _).2.1.mp free)⟩
  intro x hx
  obtain ⟨y, hy, eq⟩ := free x
  rwa [← detect.agree (incl hy) hx eq]

/-- Two further detecting lists in the output coordinates give a third-list
witness when combined with the identity coordinates. -/
theorem boundMarkTwin : BoundMarkTwin := by
  intro I _ U O D f n idRows inside lim R A B twin
  obtain ⟨eq, sq⟩ := rowsSection U D f idRows R twin.sub
  have left : Disjoint R A :=
    Set.disjoint_left.mpr fun _ hr ha ↦ (twin.left ha).2 (twin.sub hr)
  have right : Disjoint R B :=
    Set.disjoint_left.mpr fun _ hr hb ↦ (twin.right hb).2 (twin.sub hr)
  rw [← sq.2]
  refine lim _ ⟨D \ R, eq⟩ ⟨![R, A, B], ?_, ?_⟩
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact left
      | exact right
      | exact left.symm
      | exact right.symm
      | exact twin.apart
      | exact twin.apart.symm
  intro i
  fin_cases i
  · exact ⟨twin.sub.trans inside, sq.1.1⟩
  · exact ⟨twin.left.trans Set.sdiff_subset, twin.first.1.1⟩
  exact ⟨twin.right.trans Set.sdiff_subset, twin.second.1.1⟩

theorem rowsLinear : RowsLinear := by
  intro I _ U D f idRows S sub x hx i
  have eq : x = ∑ j : S, x j.val • f j.val := by
    apply (rowsSection U D f idRows S sub).2.1.1.agree hx
    · exact (rows f S).sum_mem (fun j _ ↦ (rows f S).smul_mem _
        (Submodule.subset_span ⟨j.val, j.property, rfl⟩))
    intro k hk
    erw [Finset.sum_apply, sum_eq_single_of_mem (⟨k, hk⟩ : S) (mem_univ _)]
    · simp [(idRows.2 k (sub hk)).2 k (sub hk)]
    intro j _ ne
    have diff : k ≠ j.val := fun eq ↦ ne (Subtype.ext eq.symm)
    simp [(idRows.2 j.val (sub j.property)).2 k (sub hk), diff]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun eq i

end GroupOptimization.GeneralDeltaIP.PairRepair
