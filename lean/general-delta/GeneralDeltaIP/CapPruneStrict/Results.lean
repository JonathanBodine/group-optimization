import GeneralDeltaChallenges.CapPruneLine
import GeneralDeltaIP.ZeroExtend.Results

/-! # Pinning opposite a projection of full cap -/

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Binary Cap Module Saturation Detour
open scoped Classical

variable {E : Type}

theorem pin_reduces (L : Submodule ℚ (E → ℚ)) (S : Set E) :
    modTwo (pinned L S) ≤ Block.center (modTwo L) S := by
  intro x hx
  obtain ⟨z,⟨hz,zero⟩,rfl⟩ := mem_modTwo.mp hx
  refine ⟨mem_modTwo.mpr ⟨z,hz,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  funext i
  have eq : (z i : ℚ) = 0 := congrFun (LinearMap.mem_ker.mp zero) i
  exact (congrArg (Int.cast : ℤ → ZMod 2) (Int.cast_eq_zero.mp eq)).trans Int.cast_zero

private theorem pin_padded [Fintype E] (L : Submodule ℚ (E → ℚ)) (S : Set E) :
    pinned L S = padded Sᶜ (sectionSpace L Sᶜ) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro x ⟨hx,hz⟩
    have zero := LinearMap.mem_ker.mp hz
    rw [padded,mem_cutSum,Submodule.mem_bot,compl_compl]
    exact ⟨mem_sectionSpace.mpr ⟨x,hx,by rw [compl_compl]; exact zero,rfl⟩,zero⟩
  rw [padded,finrank_cutSum,finrank_bot,add_zero,
    finrank_sectionSpace_eq_finrank_inf_ker,compl_compl]
  rfl

theorem strict : Strict := by
  intro E _ L S large
  have cap := le_antisymm (rho_project_le L S) large
  have proj := (project_of_rho_eq L S cap).1
  refine ⟨proj.symm,?_,?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq (pin_reduces L S)
    have rational : finrank ℚ (project L S) + finrank ℚ (pinned L S) = finrank ℚ L :=
      finrank_map_add_finrank_inf_ker L (restrictCoords ℚ S)
    have binary : finrank (ZMod 2) (project (modTwo L) S) +
        finrank (ZMod 2) (Block.center (modTwo L) S) = finrank (ZMod 2) (modTwo L) :=
      finrank_map_add_finrank_inf_ker (modTwo L) (restrictCoords (ZMod 2) S)
    rw [proj,finrank_modTwo,finrank_modTwo] at binary
    rw [finrank_modTwo]
    exact Nat.add_left_cancel (rational.trans binary.symm)
  rw [pin_padded,(padded_eq _ _).1,rho_section_compl_eq_one_of_project_eq L S cap]

end GroupOptimization.GeneralDeltaIP.CapPrune
