import GeneralDeltaChallenges.InterpolationMinimal
import GeneralDeltaIP.InterpolationUndo.Results
import GeneralDeltaIP.RepairRows.Results

/-! # Minimal failures and the difference between two tables -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations Block PairRepair Module Function
open scoped Classical

theorem augmentEdit : AugmentEdit := by
  intro I J _ _ W Y D R k minimal diff v base
  obtain ⟨i, hi, B, w, mid, hw, keep, change⟩ :=
    basisMove W v D R base minimal.start diff
  obtain ⟨F, small, fit⟩ := minimal.earlier B mid w hw
  let L := (Submodule.span (ZMod 2) {v i}).map Y
  refine ⟨F ⊔ L, ?_, ?_⟩
  · have nz : v i ≠ 0 := by
      intro zero
      have one := (base.2 i hi.1).2 i hi.1
      simp [zero] at one
    have rank : finrank (ZMod 2) L ≤ 1 :=
      (Submodule.finrank_map_le _ _).trans_eq (finrank_span_singleton nz)
    have := Submodule.finrank_sup_add_finrank_inf_eq F L
    omega
  intro j hj
  by_cases eq : j = i
  · subst j
    have mem : Y (v i) ∈ L := ⟨v i, Submodule.subset_span rfl, rfl⟩
    exact ⟨Y (v i), Submodule.mem_sup_right mem, by simp [wt]⟩
  have old : j ∈ D \ {i} := ⟨hj, eq⟩
  obtain ⟨e, he, few⟩ := fit j (keep old)
  have mem : Y (w j) - Y (v j) ∈ L := ⟨_, change j old, map_sub _ _ _⟩
  refine ⟨e - (Y (w j) - Y (v j)), Submodule.sub_mem _
    (Submodule.mem_sup_left he) (Submodule.mem_sup_right mem), ?_⟩
  rw [comp_apply, show Y (v j) - (e - (Y (w j) - Y (v j))) = Y (w j) - e by abel]
  exact few

theorem findMinimal : FindMinimal := by
  intro I J _ _ W Y R k start fail
  let A := {B | chart W B ∧ ¬ low W Y B k}
  obtain ⟨D, ⟨stop, bad⟩, least⟩ := Set.exists_min_image A (fun B ↦ (B \ R).ncard)
    A.toFinite fail
  refine ⟨D, start, stop, bad, ?_⟩
  intro B mid v base
  by_contra no
  exact mid.2.2.not_ge (least B ⟨base.1, fun h ↦ no (h v base)⟩)

theorem betweenTables_of_bound (b : SmallChange) : BetweenTables := by
  intro I J _ _ W Y D R k minimal v w dv rw' l fixed moved
  refine le_trans (Submodule.finrank_mono ?_) (b W Y D R k minimal v dv)
  have image : rows (Y ∘ v) (D \ R) = (rows v (D \ R)).map Y := by
    rw [rows, rows, Submodule.map_span, Set.image_image, Function.comp_def]
  rw [image, (rowsSection W D v dv (D \ R) Set.sdiff_subset).1]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, _, rfl⟩
  refine ⟨w i.val - v (l i).val, ?_, map_sub _ _ _⟩
  have first := rw'.2 i.val i.property
  have second := dv.2 (l i).val (l i).property
  refine mem_cut.mpr ⟨W.sub_mem first.1 second.1, ?_⟩
  intro j hj
  have hit : j ∈ R := by_contra fun off ↦ hj.2 ⟨hj.1, off⟩
  rw [Pi.sub_apply, first.2 j hit, second.2 j hj.1]
  by_cases inside : i.val ∈ D
  · rw [fixed i inside, sub_self]
  have ne : j ≠ i.val := fun e ↦ inside (e ▸ hj.1)
  have diff : j ≠ (l i).val := fun e ↦ moved i inside (e ▸ hit)
  rw [ite_eq_right ne, ite_eq_right diff, sub_self]

end GroupOptimization.GeneralDeltaIP.Interpolation
