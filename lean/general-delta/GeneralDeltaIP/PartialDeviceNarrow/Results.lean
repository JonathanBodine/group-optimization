import GeneralDeltaChallenges.PartialDevice
import GeneralDeltaIP.BlockWidthCells.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Restricting a device frame to whole blocks -/

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Binary Relations Block Device BlockWidth

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

theorem narrow_apply (fr : Frame t s Y f) (X : Set C) {x : Bits E} (hx : x ∈ Y) :
    narrow t s X f (restrictCoords (ZMod 2) (t ⁻¹' X) x) =
      restrictCoords (ZMod 2) (s ⁻¹' X) (f x) := by
  have back : embed (t ⁻¹' X) (restrictCoords (ZMod 2) (t ⁻¹' X) x) =
      (t ⁻¹' X).indicator x := by
    funext i
    by_cases hi : i ∈ t ⁻¹' X <;> simp [embed,restrictCoords,Set.indicator,hi]
  rw [narrow,LinearMap.comp_apply,LinearMap.comp_apply,back,fr.blockMap X x hx]
  exact funext fun j ↦ Set.indicator_of_mem j.property _

private theorem narrow_image (fr : Frame t s Y f) (X : Set C) {A : Space E} (sub : A ≤ Y) :
    (project A (t ⁻¹' X)).map (narrow t s X f) = project (A.map f) (s ⁻¹' X) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨f x,⟨x,hx,rfl⟩,(narrow_apply fr X (sub hx)).symm⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,narrow_apply fr X (sub hx)⟩

private theorem restrict_pins (Y : Space E) {P S : Set E} (sub : P ⊆ S) :
    center (project Y S) (Subtype.val ⁻¹' P) = project (center Y P) S := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨x,hx,rfl⟩,off⟩ := Wing.mem_center_iff.mp hz
    exact ⟨x,Wing.mem_center_iff.mpr ⟨hx,fun i hi ↦ off ⟨i,sub hi⟩ hi⟩,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hx
  exact Wing.mem_center_iff.mpr ⟨⟨x,mem,rfl⟩,fun i hi ↦ off i hi⟩

private theorem restrict_mask (t : E → C) (X A : Set C) (x : Bits E) :
    (within t X ⁻¹' A).indicator (restrictCoords (ZMod 2) (t ⁻¹' X) x) =
      restrictCoords (ZMod 2) (t ⁻¹' X) ((t ⁻¹' A).indicator x) := by
  funext i
  by_cases hi : t i.val ∈ A <;> simp [Set.indicator,within,restrictCoords,hi]

theorem subframe : Narrow := by
  intro E M C _ _ _ t s Y f fr X
  constructor
  · rintro A _ ⟨x,hx,rfl⟩
    exact ⟨_,fr.blocks A x hx,(restrict_mask t X A x).symm⟩
  · rintro A _ ⟨x,hx,rfl⟩
    rw [restrict_mask,narrow_apply fr X (fr.blocks A x hx),fr.blockMap A x hx,
      narrow_apply fr X hx,restrict_mask]
  · rw [narrow_image fr X le_rfl]
    exact withinCells _ _ _ fr.shape
  · intro j
    obtain ⟨x,hx,live⟩ := fr.live j
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [narrow_apply fr X hx]
    exact live
  · intro i j same agree
    apply Subtype.ext
    apply fr.distinct _ _ same
    intro x hx
    have eq := agree _ ⟨x,hx,rfl⟩
    rw [narrow_apply fr X hx] at eq
    exact eq
  intro j
  obtain ⟨P,sub,eq⟩ := fr.expose j
  have inside : P ⊆ t ⁻¹' X := by
    intro i hi
    change t i ∈ X
    rw [show t i = s j from sub hi]
    exact j.property
  have one : (Subtype.val : ↥(s ⁻¹' X) → M) ⁻¹' {j.val} = {j} := by
    ext i
    exact Subtype.val_inj
  refine ⟨Subtype.val ⁻¹' P,fun _ h ↦ sub h,?_⟩
  rw [restrict_pins Y inside,narrow_image fr X (show center Y P ≤ Y from inf_le_left),
    eq,narrow_image fr X le_rfl,← one,restrict_pins _ (Set.singleton_subset_iff.mpr j.property)]

end GroupOptimization.GeneralDeltaIP.PartialDevice
