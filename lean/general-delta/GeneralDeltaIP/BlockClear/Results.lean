import GeneralDeltaIP.BlockClear.Pins

/-! # Private clearing preserves cut order

A whole shore realizes all its private entries even in the section.
Pinning them reduces both the section and projection ranks by the
same amount, leaving their difference unchanged (0cd950cacba72db5).
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Binary Module Pivots

theorem clear_eq : Clear := by
  classical
  intro ι C _ _ U p I S hp hs
  have loss (V : Submodule (ZMod 2) (S → ZMod 2)) (hV : sectionSpace U S ≤ V) :
      finrank (ZMod 2) ↥(V ⊓ LinearMap.ker (slots S I)) + Nat.card ↥(S ∩ I) =
        finrank (ZMod 2) V := by
    have top : V.map (slots S I) = ⊤ :=
      eq_top_iff.mpr ((hp.slots_section hs).symm.le.trans (Submodule.map_mono hV))
    have rank := finrank_map_add_finrank_inf_ker V (slots S I)
    rw [top,finrank_top,finrank_pi,add_comm] at rank
    rw [Nat.card_eq_fintype_card]
    exact rank
  have proj := loss _ (sectionSpace_le_project U S)
  have sect := loss _ le_rfl
  rw [← hp.project_center hs] at proj
  rw [← section_center] at sect
  refine ⟨proj,?_⟩
  have := cutOrder_add_finrank_sectionSpace U S
  have := cutOrder_add_finrank_sectionSpace (center U I) S
  omega

end GroupOptimization.GeneralDeltaIP.Block
