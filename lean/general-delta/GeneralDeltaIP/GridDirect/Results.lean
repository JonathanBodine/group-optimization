import GeneralDeltaIP.GridDirect.Basic

/-! # Reserving one strand and contracting independent circuit families -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block

theorem oneReserve : OneReserve := by
  intro E _ U P R h r
  have rest := Reserve.pin h (Set.singleton_subset_iff.mpr r)
  rw [Set.sUnion_singleton] at rest
  refine Reserve.direct rest ?_
  rintro C ⟨c,ne⟩
  have dep := (h.pair C c R r ne).pin R
  have eq : (C ∪ R) \ R = C := by
    refine Set.Subset.antisymm (fun _ m ↦ m.1.resolve_right m.2) ?_
    exact fun _ m ↦ ⟨.inl m,Set.disjoint_left.mp (h.apart C c R r ne) m⟩
  rwa [eq] at dep

theorem pinDirect : PinDirect := by
  intro E _ U P dir
  refine ⟨dir.bundle,fun Q sub ↦ Reserve.direct (Reserve.pin dir.bundle sub) ?_⟩
  intro C c
  have dep := (dir.circuit C c.1).dependency.pin (⋃₀ Q)
  rwa [Reserve.avoid dir.toPieces sub c] at dep

end GroupOptimization.GeneralDeltaIP.Grid
