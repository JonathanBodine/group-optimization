import GeneralDeltaIP.DevicePins.Paste
import GeneralDeltaIP.DevicePins.Reading

/-! # Physical pins induce mark pins in a product of frames -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary Block Function Finset
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

variable [Fintype E] [Fintype M]

/-- If a prescribed block agrees with every universally pinned mark, it is
attainable at the physical pins. Indeed, each linear test that vanishes on
all pinned lifts is either identically zero or one of these marks. -/
theorem Pins.matching {S : Set M} (shape : Shape (Y.map f) S) {P : Set E}
    {x : Bits E} (hx : x ∈ Y)
    (zero : ∀ j ∈ S, (∀ y ∈ center Y P, f y j = 0) → f x j = 0) :
    ∃ y ∈ center Y P, Set.EqOn (f y) (f x) S := by
  let r := (restrictCoords (ZMod 2) S).comp f
  have mem : r x ∈ (center Y P).map r := by
    rw [← dual_dual ((center Y P).map r),mem_dual]
    intro w hw
    let a := (dotProductBilin (ZMod 2) (ZMod 2) w).comp r
    have kill (y) (_ : y ∈ Y) (off : ∀ j ∈ S, f y j = 0) : a y = 0 := by
      have eq : r y = 0 := funext fun j ↦ off _ j.property
      change w ⬝ᵥ r y = 0
      rw [eq,dotProduct_zero]
    change a x = 0
    rcases oneReading _ _ _ _ shape kill with all | ⟨j,hj,eq⟩
    · exact all _ hx
    rw [eq x hx]
    apply zero j hj
    intro y hy
    rw [← eq y hy.1]
    change w ⬝ᵥ r y = 0
    rw [dotProduct_comm]
    exact mem_dual.mp hw _ ⟨y,hy,rfl⟩
  obtain ⟨y,hy,eq⟩ := mem
  exact ⟨y,hy,fun j hj ↦ congrFun eq ⟨j,hj⟩⟩

theorem pinMarks : PinMarks := by
  intro E M C _ _ _ t s Y f h P
  let Q := {j | ∀ y ∈ center Y P, f y j = 0}
  refine ⟨Q,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Wing.mem_center_iff.mpr ⟨⟨x,hx.1,rfl⟩,fun _ hj ↦ hj x hx⟩
  intro z hz
  obtain ⟨⟨x,hx,rfl⟩,zero⟩ := Wing.mem_center_iff.mp hz
  apply h.glue
  intro i
  obtain ⟨y,hy,eq⟩ := Pins.matching (P := P) (h.shape i) hx (fun j _ hj ↦ zero j hj)
  exact ⟨y,hy.1,fun e he _ ↦ (Wing.mem_center_iff.mp hy).2 e he,eq⟩

end GroupOptimization.GeneralDeltaIP.Device
