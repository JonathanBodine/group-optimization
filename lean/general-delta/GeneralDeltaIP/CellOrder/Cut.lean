import GeneralDeltaIP.CellOrder.Parity
import GeneralDeltaIP.Binary.CutOrder

/-! # A single cell has cut order at most two

Projection onto a whole cell factors through the local domain. Its
kernel under the public map gives precisely the supported section.
This bounds the order by the dimension of the cell's public readings.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Pair

open Binary Module

variable {ι V C : Type} [Fintype ι] [Fintype V]
variable {A : Submodule (ZMod 2) (ι → ZMod 2)}
variable {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)} {tag : ι → C}

omit [Fintype V] in
theorem cutOrder_le_finrank_readings {S : Set ι}
    (h : ∀ x ∈ A, S.indicator x ∈ A) :
    cutOrder (A ⊓ LinearMap.ker f) S ≤ finrank (ZMod 2) ((onSet A S).map f) := by
  classical
  have hp : project (A ⊓ LinearMap.ker f) S ≤ project (onSet A S) S := by
    rintro _ ⟨x,hx,rfl⟩
    refine mem_project.mpr ⟨S.indicator x,mem_onSet.mpr
      ⟨h x hx.1,Set.support_indicator_subset⟩,?_⟩
    exact funext fun i ↦ Set.indicator_of_mem i.property x
  have he : finrank (ZMod 2) (sectionSpace (A ⊓ LinearMap.ker f) S) =
      finrank (ZMod 2) ↥(onSet A S ⊓ LinearMap.ker f) := by
    rw [finrank_sectionSpace_eq_finrank_inf_ker,onSet,inf_right_comm]
  have hcut := cutOrder_add_finrank_sectionSpace (A ⊓ LinearMap.ker f) S
  rw [he] at hcut
  have := (Submodule.finrank_mono hp).trans (finrank_project_le (onSet A S) S)
  have := finrank_map_add_finrank_inf_ker (onSet A S) f
  omega

theorem Cells.cutOrder_le (h : Cells A tag f) (c : C) :
    cutOrder (A ⊓ LinearMap.ker f) (tag ⁻¹' {c}) ≤ 2 := by
  obtain ⟨W,hw,hf⟩ := h.2.2 c
  have hs : Supported ((onSet A (tag ⁻¹' {c})).map f) W := by
    rintro _ ⟨x,hx,rfl⟩
    exact hf x (mem_onSet.mp hx).1 (mem_onSet.mp hx).2
  refine (cutOrder_le_finrank_readings (h.1 {c})).trans ((hs.finrank_even_le ?_).trans
    (by omega))
  rintro _ ⟨x,hx,rfl⟩
  exact h.2.1 _ (mem_onSet.mp hx).1

end GroupOptimization.GeneralDeltaIP.Pair
