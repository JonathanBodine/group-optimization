import GeneralDeltaIP.DeviceSplit.Expose

/-! # Reading a witness after refining the block partition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem Listed.same [Fintype E] (h : Listed t s Y f) {i j : M}
    (agree : ∀ y ∈ Y, f y i = f y j) : i = j := by
  apply h.distinct i j _ agree
  by_contra ne
  obtain ⟨v,hv,hit⟩ := h.live i
  have eq := agree _ (h.blocks {s i} v hv)
  rw [h.blockMap {s i} v hv,Set.indicator_of_mem (show i ∈ s ⁻¹' {s i} from rfl),
    Set.indicator_of_notMem (show j ∉ s ⁻¹' {s i} from Ne.symm ne)] at eq
  exact hit eq

theorem splitFrame_of_parts (make : ColourWords) (image : SplitImage) (paste : ColourBlocks) :
    SplitFrame := by
  intro E M C _ _ _ t s Y f h
  obtain ⟨t',col⟩ := make _ _ _ _ h
  obtain ⟨ind,shape⟩ := image _ _ _ _ h
  obtain ⟨blocks,act⟩ := paste _ _ _ _ col ind
  refine ⟨t',blocks,act,shape,h.live,fun _ _ _ ↦ h.same,?_⟩
  intro j
  obtain ⟨x,hx,_,read⟩ := h.witness j
  refine ⟨support x,?_,exposeWord _ _ _ _ hx read⟩
  rcases (col x hx).2 with off | ⟨i,other,sub⟩
  · obtain ⟨y,hy,ne⟩ := h.live j
    exact absurd ((read _ hy).symm.trans (off _ hy)) ne
  have eq : i = j := h.same fun y hy ↦ (other y hy).symm.trans (read y hy)
  exact eq ▸ sub

end GroupOptimization.GeneralDeltaIP.Device
