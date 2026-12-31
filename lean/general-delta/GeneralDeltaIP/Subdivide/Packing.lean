import GeneralDeltaIP.Subdivide.Project
import GeneralDeltaIP.Mirror.Packing

/-! # Pulling a disjoint packing back to the original vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

open Mirror.Subdivision

theorem subdivisionPacking : SubdivisionPacking := by
  intro V U _ _ G J f sub q pack A valid apart
  have good (X) (hx : X ∈ A) := sub.pull_bad (valid X hx).2.1 (valid X hx).2.2
  have disj (X) (hx : X ∈ A) (Y) (hy : Y ∈ A) (ne : X ≠ Y) :
      Disjoint (pull f X) (pull f Y) :=
    disjoint_left.mpr fun _ h k ↦ disjoint_left.mp (apart X hx Y hy ne)
      (mem_pull.mp h) (mem_pull.mp k)
  have inj : Set.InjOn (pull f) A := by
    intro X hx Y hy eq
    by_contra ne
    obtain ⟨v, hv⟩ := (good X hx).2.nonempty
    exact disjoint_left.mp (disj X hx Y hy ne) hv (eq ▸ hv)
  rw [← card_image_of_injOn inj]
  apply pack
  · intro Z hz
    obtain ⟨X, hx, rfl⟩ := mem_image.mp hz
    exact ⟨subset_univ _, good X hx⟩
  intro Z hz W hw ne
  obtain ⟨X, hx, rfl⟩ := mem_image.mp hz
  obtain ⟨Y, hy, rfl⟩ := mem_image.mp hw
  exact disj X hx Y hy (fun eq ↦ ne (congrArg (pull f) eq))

end GroupOptimization.GeneralDeltaIP.Gain
