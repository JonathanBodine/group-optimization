import GeneralDeltaIP.MarkSimple.Simple
import GeneralDeltaIP.MarkStop.Results

/-! # Size and simplicity of linked frames -/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset

theorem Frame.size {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {e : C → Fin 3 → ι} (h : Frame B e) :
    18 ≤ Fintype.card ι := by
  let f := fun z : C × Fin 3 ↦ e z.1 z.2
  have inj : Function.Injective f := by
    rintro ⟨c,i⟩ ⟨d,j⟩ eq
    have same : c = d := by_contra fun ne ↦
      h.separate c (mem_univ _) d (mem_univ _) ne i j eq
    subst d
    exact Prod.ext rfl (h.inj c eq)
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin] at bound
  have := h.many
  omega

theorem simpleFrame : SimpleFrame := simple_of_stop stop

end GroupOptimization.GeneralDeltaIP.Mark
