import GeneralDeltaChallenges.PartialDevice
import GeneralDeltaIP.Replication.Read
import GeneralDeltaIP.WingCost.Basic

/-! # Relabelling the physical coordinates of a device -/

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Relations Device Replication Block
open scoped Classical

private theorem center_relabel {E F : Type} (Y : Space E) (e : F ≃ E) (P : Set E) :
    center (copies Y e) (e ⁻¹' P) = copies (center Y P) e := by
  ext x
  rw [Wing.mem_center_iff]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,zero⟩
    refine ⟨y,Wing.mem_center_iff.mpr ⟨hy,?_⟩,rfl⟩
    intro i hi
    obtain ⟨k,rfl⟩ := e.surjective i
    exact zero k hi
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
  exact ⟨⟨y,mem,rfl⟩,fun k hk ↦ zero (e k) hk⟩

theorem changeLabels : Change := by
  intro E M C F _ _ _ _ t s Y f fr e
  let g := f.comp (read (ZMod 2) e.symm)
  have value (y : Bits E) : g (read (ZMod 2) e y) = f y := by
    exact congrArg f (funext fun i ↦ congrArg y (e.apply_symm_apply i))
  have image (U : Space E) : (copies U e).map g = U.map f := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,(value y).symm⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,value y⟩
  have keep (A : Set C) (y : Bits E) :
      ((t ∘ e) ⁻¹' A).indicator (read (ZMod 2) e y) =
        read (ZMod 2) e ((t ⁻¹' A).indicator y) := by
    funext k
    simp [Set.indicator]
  change Frame (t ∘ e) s (copies Y e) g
  constructor
  · rintro A _ ⟨y,hy,rfl⟩
    exact ⟨_,fr.blocks A y hy,(keep A y).symm⟩
  · rintro A _ ⟨y,hy,rfl⟩
    rw [keep,value,value,fr.blockMap A y hy]
  · rw [image]
    exact fr.shape
  · intro j
    obtain ⟨y,hy,live⟩ := fr.live j
    exact ⟨_,⟨y,hy,rfl⟩,by rw [value]; exact live⟩
  · intro i j same agree
    apply fr.distinct i j same
    intro y hy
    rw [← value y]
    exact agree _ ⟨y,hy,rfl⟩
  intro j
  obtain ⟨P,sub,eq⟩ := fr.expose j
  refine ⟨e ⁻¹' P,fun _ hi ↦ sub hi,?_⟩
  rw [center_relabel,image,image,eq]

end GroupOptimization.GeneralDeltaIP.PartialDevice
