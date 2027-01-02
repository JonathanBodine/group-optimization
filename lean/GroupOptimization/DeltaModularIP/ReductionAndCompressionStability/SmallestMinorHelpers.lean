import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

theorem smallestMinor_aux_keeps {V : BinarySpace E} {t : C → Fin 3 → E}
    {W : BinarySpace F} {s : C → Fin 3 → F} :
    KeepsTriples V t W s ↔ Mark.Tagged V t W s := by
  constructor
  · rintro ⟨f, Q, dis, eq, rfl⟩
    exact ⟨f, Q, f.injective, fun j h ↦ Set.disjoint_left.mp dis h (Set.mem_range_self j),
      eq, rfl⟩
  rintro ⟨f, Q, inj, off, eq, rfl⟩
  refine ⟨⟨f, inj⟩, Q, Set.disjoint_left.mpr ?_, eq, rfl⟩
  rintro _ h ⟨j, rfl⟩
  exact off j h

end GroupOptimization.DeltaModularIP.Reduction
end
