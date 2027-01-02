import GroupOptimization.DeltaModularIP.Shared.PortMap.PortReader

/-! # A strongly polynomial IP solver with a supplied TU comparison -/


/-! # Nonexpansion of the two coefficient operations -/

namespace GroupOptimization.DeltaModularIP.Shared

namespace Binary

/-- Adding a fixed subspace cannot increase distance. -/
theorem distance_sup_le {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (U V W : Submodule K E) :
    distance (U ⊔ W) (V ⊔ W) ≤ distance U V := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U W
  have := Submodule.finrank_sup_add_finrank_inf_eq V W
  have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) W
  have := Submodule.finrank_mono (show U ⊓ V ⊓ W ≤ U ⊓ W from inf_le_inf inf_le_left le_rfl)
  have := Submodule.finrank_mono (show U ⊓ V ⊓ W ≤ V ⊓ W from inf_le_inf inf_le_right le_rfl)
  have := Submodule.finrank_mono (show (U ⊓ V) ⊔ W ≤ (U ⊔ W) ⊓ (V ⊔ W) from
    le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl))
  unfold distance
  omega

end Binary

namespace PortMap

open Binary

theorem near :
    open Finset Matrix Module Function in
    open PortMinor PortSign Saturation in
    open scoped Classical in
    ∀ {K : Type} [Field K] {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p},
      (∀ U V : Submodule K (Ports I Y → K), distance (rebuild K D U) (rebuild K D V) ≤ distance U V) ∧
      (∀ L R : Submodule K (Labels E Y → K),
        distance (coefficients K D L) (coefficients K D R) ≤ distance L R) := by
  intro K _ I Y _ _ E _ p D
  constructor
  · intro U V
    rw [rebuild,rebuild,sup_comm (core K D),sup_comm (core K D)]
    exact (distance_sup_le _ _ _).trans (distance_map_le U V (install K D))
  exact fun L R ↦ distance_map_le L R (pull K D)

end PortMap

end GroupOptimization.DeltaModularIP.Shared
