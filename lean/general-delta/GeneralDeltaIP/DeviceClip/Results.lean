import GeneralDeltaChallenges.DeviceClip
import GeneralDeltaIP.DeviceCut.Expand
import GeneralDeltaIP.WingCost.Basic

/-! # The dimension and cost of clipping at a union of blocks -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary Module Function
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y U : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

theorem clipped_eq (frame : Frame t s Y f) (real : Realizes Y f U) (A : Set M) (B : Set C) :
    clipped U f (t ⁻¹' B) A =
      (project (U.map f) A).map (keep ((Subtype.val : A → M) ⁻¹' (s ⁻¹' B))) := by
  have eq (x) (hx : x ∈ U) :
      restrictCoords (ZMod 2) A (f (keep (t ⁻¹' B) x)) =
      keep ((Subtype.val : A → M) ⁻¹' (s ⁻¹' B)) (restrictCoords (ZMod 2) A (f x)) := by
    change restrictCoords (ZMod 2) A (f ((t ⁻¹' B).indicator x)) = _
    rw [frame.blockMap B x (real.1 hx)]
    funext i
    exact (Set.indicator_comp_right (s := s ⁻¹' B) (g := f x) (Subtype.val : A → M)).symm
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,(eq x hx).symm⟩
  rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,eq x hx⟩

theorem clipCost : ClipCost := by
  intro E M C _ _ _ t s Y f frame U real A B assigns
  have sub : sectionSpace (U.map f) A ≤ clipped U f (t ⁻¹' B) A := by
    intro z hz
    obtain ⟨_,⟨x,hx,rfl⟩,zero,rfl⟩ := mem_sectionSpace.mp hz
    have onA : support (f x) ⊆ A :=
      fun i hi ↦ by_contra fun out ↦ hi (congrFun zero ⟨i,out⟩)
    have eq := (Cuts.blocks frame real B hx (assigns.1 _ ⟨x,hx,rfl⟩ onA)).2
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,eq⟩,rfl⟩
  have common := Submodule.finrank_mono (le_inf (sectionSpace_le_project _ _) sub)
  have size : finrank (ZMod 2) (clipped U f (t ⁻¹' B) A) ≤
      finrank (ZMod 2) (project (U.map f) A) := by
    rw [clipped_eq frame real]
    exact Submodule.finrank_map_le _ _
  have order := cutOrder_add_finrank_sectionSpace (U.map f) A
  rw [distance,max_eq_left size]
  omega

theorem finrank_keep [Fintype E] (U : Space E) (D : Set E) :
    finrank (ZMod 2) (U.map (keep D)) = finrank (ZMod 2) (project U D) := by
  have eq : U.map (keep D) = Block.keep U D := by
    ext x
    rw [Wing.mem_keep_iff]
    rfl
  rw [eq,Block.keep,finrank_cutSum,finrank_bot,add_zero]

theorem clipSize : ClipSize := by
  intro E M C _ _ _ t s Y f _ U _ A B
  unfold clipped
  exact (finrank_project_le _ _).trans
    ((Submodule.finrank_map_le _ _).trans_eq (finrank_keep U _))

end GroupOptimization.GeneralDeltaIP.Device
