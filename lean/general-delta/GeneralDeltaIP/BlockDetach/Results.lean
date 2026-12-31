import GeneralDeltaIP.BlockReplace.Results
import GeneralDeltaIP.BlockSelect.Results
import GeneralDeltaIP.BlockTable.Results
import GeneralDeltaIP.BlockChain.Results
import GeneralDeltaIP.BlockStair.Results

/-! # A quantitative bound on simultaneous bad order-one blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

theorem freeBound : FreeBound := by
  intro ι C _ _ U p T hfree hbad
  choose f hb hn using fun c : ↥T ↦ (hbad c c.property).2
  obtain ⟨I,E,h⟩ := buildTable U p T f hfree hb
  by_contra! many
  obtain ⟨a,b,r,hs⟩ := staircase (Flag.nonregularity U + 2) E h.inj
    (by rw [Fintype.card_coe]; exact many)
  have := tableBound U p T f I E _ a b r h hs hb hn
  omega

theorem detach : Detach := by
  intro ι C _ _ U p T h
  obtain ⟨Y,H,L,hy,hf,hd,rfl,hc⟩ := select U p T (fun c hm ↦ (h c hm).1.1)
  have hq := freeBound U p Y hf (fun c hm ↦ (h c (hy hm)).1)
  obtain ⟨V,hv,he,hb⟩ := replace_eq U p H L Y.card hd hc
    (fun c hm ↦ (h c (mem_union.mpr (Or.inl hm))).2.2)
    (fun c hm ↦ (h c (mem_union.mpr (Or.inr hm))).2.1)
  exact ⟨H,L,V,hd,rfl,hv,he.trans (Nat.mul_le_mul_left _ hq),hb⟩

end GroupOptimization.GeneralDeltaIP.Block
