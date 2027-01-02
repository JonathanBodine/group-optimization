import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

/-! ## The three tools -/

section

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program

section

variable {Ω : Type*} {E : Env Ω} {x : Ω → Value} {P : Ω → Value → Prop}

local notation "NearComputes" => ProgramBounds.ComputesProgram

theorem nearSignedBlocks_aux_return (h : Act E x) (ok : ∀ i, P i (x i)) :
    NearComputes E P := by
  obtain ⟨p, a, ha, ht, hw⟩ := h
  exact ⟨.code p, a, x, fun i ↦ .code (ha i), fun i ↦ (Seed.Integral.noCalls (ha i)).1,
    ht, hw, ok⟩

end
end
end GroupOptimization.DeltaModularIP
end
