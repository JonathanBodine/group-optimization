import GeneralDeltaIP.TerminalThin.Markers

/-! # Reading the order of a cut of the marker list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C M V J R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}
variable [Fintype E] [Fintype J] {Y : Space E} {x : Bits E} {j : J}
    {S : Set (Marker X c)}

theorem in_markers {w : Bits (Marker X c)} :
    w ∈ A.comap (load X c) ⊔ only S ↔ load X c w ∈ A ⊔ (only S).map (load X c) := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨_,hx,_,⟨y,hy,rfl⟩,(map_add _ _ _).symm⟩
  intro h
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,eq⟩ := Submodule.mem_sup.mp h
  refine Submodule.mem_sup.mpr ⟨w-y,Submodule.mem_comap.mpr ?_,y,hy,sub_add_cancel ..⟩
  rwa [map_sub,← eq,add_sub_cancel_right]

theorem marker_image (g : Bits E →ₗ[ZMod 2] Bits R) :
    ((A ⊔ (only S).map (load X c)) ⊓ (only Sᶜ).map (load X c)).map g =
      ((A.comap (load X c) ⊔ only S) ⊓ only Sᶜ).map (g.comp (load X c)) := by
  ext v
  constructor
  · rintro ⟨_,⟨hx,w,hw,rfl⟩,rfl⟩
    exact ⟨w,⟨in_markers.mpr hx,hw⟩,rfl⟩
  rintro ⟨w,⟨hw,h⟩,rfl⟩
  exact ⟨_,⟨in_markers.mp hw,w,h,rfl⟩,rfl⟩

theorem marker_below (stage : Stage A p g X c) :
    A ⊔ (only S).map (load X c) ≤ X := by
  apply sup_le stage.contains
  rintro _ ⟨x,_,rfl⟩
  exact (load_range stage.split).le ⟨x,rfl⟩

end GroupOptimization.GeneralDeltaIP.Terminal
