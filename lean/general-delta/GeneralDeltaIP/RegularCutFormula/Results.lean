import GeneralDeltaChallenges.RegularCuts
import GeneralDeltaIP.BinaryFixed.Results
import GeneralDeltaIP.Binary.CutOrder

/-! # Projection ranks of a reduced table -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module BinaryCode Binary
open scoped Classical

theorem projectionRank {n : ℕ} (B : Mat n) (red : Reduced B) (S : Finset (Fin n)) :
    finrank (ZMod 2) (project (space B) (↑S : Set (Fin n))) =
      (pivots B ∩ S).card + (rect B Sᶜ S).rank := by
  let P := pivots B ∩ S
  let v := fun (i : ↥P) ↦ (rect B P S).row i
  let w := (rect B Sᶜ S).row
  let U := Submodule.span (ZMod 2) (Set.range v)
  let V := Submodule.span (ZMod 2) (Set.range w)
  have span : project (space B) (↑S : Set (Fin n)) = U ⊔ V := by
    rw [project,space,Submodule.map_span,← Set.range_comp]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hs : i ∈ S
      · by_cases hp : i ∈ pivots B
        · exact (le_sup_left : U ≤ U ⊔ V)
            (Submodule.subset_span ⟨⟨i,mem_inter.mpr ⟨hp,hs⟩⟩,rfl⟩)
        have zero : B.row i = 0 := by
          change B i = 0
          simpa [pivots] using hp
        rw [Function.comp_apply,zero,map_zero]
        exact Submodule.zero_mem _
      exact (le_sup_right : V ≤ U ⊔ V)
        (Submodule.subset_span ⟨⟨i,mem_compl.mpr hs⟩,rfl⟩)
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i.val,rfl⟩
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  let a : ↥P → ↥S := fun j ↦ ⟨j.val,(mem_inter.mp j.property).2⟩
  have entry (j i : ↥P) : v i (a j) = if i = j then 1 else 0 := by
    change B i.val j.val = _
    simp [red _ (mem_inter.mp j.property).1]
  have zero (j : ↥P) (i : ↥(Sᶜ)) : w i (a j) = 0 := by
    have ne : i.val ≠ j.val := fun h ↦
      mem_compl.mp i.property (h.symm ▸ (mem_inter.mp j.property).2)
    exact (red _ (mem_inter.mp j.property).1 i.val).trans (ite_eq_right ne)
  have ind : LinearIndependent (ZMod 2) v := by
    refine Fintype.linearIndependent_iff.mpr fun c h j ↦ ?_
    simpa [sum_apply,entry] using congrFun h (a j)
  have trivial : U ⊓ V = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hu,hv⟩
    change x ∈ Submodule.span (ZMod 2) (Set.range v) at hu
    change x ∈ Submodule.span (ZMod 2) (Set.range w) at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hu hv
    obtain ⟨c,rfl⟩ := hu
    obtain ⟨d,eq⟩ := hv
    have hc : c = 0 := by
      funext j
      simpa [sum_apply,entry,zero] using (congrFun eq (a j)).symm
    rw [hc]
    simp
  have dims := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [trivial,finrank_bot,add_zero] at dims
  rw [span,rank_eq_finrank_span_row]
  refine dims.trans ?_
  unfold U
  rw [finrank_span_eq_card ind,Fintype.card_coe]

theorem cutFormula : CutFormula := by
  intro n B red S
  have eq := cutOrder_add_finrank (space B) (↑S : Set (Fin n))
  rw [dimension B red,projectionRank B red S,← Finset.coe_compl,
    projectionRank B red Sᶜ,compl_compl] at eq
  have count := card_sdiff_add_card_inter (pivots B) S
  rw [sdiff_eq_inter_compl] at count
  unfold order
  omega

end GroupOptimization.GeneralDeltaIP.RecoverRegular
