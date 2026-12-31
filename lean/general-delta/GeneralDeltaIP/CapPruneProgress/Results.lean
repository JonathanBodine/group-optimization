import GeneralDeltaChallenges.CapPrunePivot
import GeneralDeltaIP.CapPruneStrict.Results

/-! # A surviving binary coordinate forces descent on a rational line -/

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Binary Block Cap Detour Module Saturation
open scoped Classical

private theorem ker_le {E : Type} (K : Type) [Field K] {D R : Set E} (sub : D ⊆ R) :
    LinearMap.ker (restrictCoords K R) ≤ LinearMap.ker (restrictCoords K D) := by
  intro x hx
  exact LinearMap.mem_ker.mpr (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hx) ⟨i,sub i.property⟩)

theorem progress : Progress := by
  rintro E _ L W D R ⟨_,dim,big⟩ sub ⟨x,hx,live⟩
  by_contra! full
  obtain ⟨_,pin,small⟩ := strict L R full
  rw [← pin] at hx
  have pos : 1 ≤ finrank ℚ (project (pinned L R) W) := by
    apply le_trans _ (finrank_project_modTwo_le (pinned L R) W)
    apply Nat.one_le_iff_ne_zero.mpr
    intro zero
    have mem : restrictCoords (ZMod 2) W x ∈ project (modTwo (pinned L R)) W :=
      mem_project.mpr ⟨x,hx,rfl⟩
    rw [Submodule.finrank_eq_zero.mp zero,Submodule.mem_bot] at mem
    exact live mem
  have incl : pinned L R ≤ pinned L D := inf_le_inf_left _ (ker_le ℚ sub)
  have eq := Submodule.eq_of_le_of_finrank_le (project_mono incl W) (dim.trans_le pos)
  rw [← eq] at big
  exact big.not_ge ((rho_project_le (pinned L R) W).trans small)

theorem cost : Cost := by
  rintro E _ L W D ⟨sub,dim,_⟩
  have incl : center (modTwo L) W ≤ center (modTwo L) D :=
    inf_le_inf_left _ (ker_le (ZMod 2) sub)
  rw [distance_of_le incl]
  have pin : pinned L D ⊓ LinearMap.ker (restrictCoords ℚ W) = pinned L W := by
    rw [pinned,pinned,inf_assoc,inf_eq_right.mpr (ker_le ℚ sub)]
  have line := finrank_map_add_finrank_inf_ker (pinned L D) (restrictCoords ℚ W)
  rw [pin] at line
  change finrank ℚ (project (pinned L D) W) + _ = _ at line
  have rat : finrank ℚ (project L D) + finrank ℚ (pinned L D) = finrank ℚ L :=
    finrank_map_add_finrank_inf_ker L (restrictCoords ℚ D)
  have red : finrank (ZMod 2) (project (modTwo L) D) + finrank (ZMod 2) (center (modTwo L) D) =
      finrank (ZMod 2) (modTwo L) :=
    finrank_map_add_finrank_inf_ker (modTwo L) (restrictCoords (ZMod 2) D)
  have lower := Submodule.finrank_mono (pin_reduces L W)
  rw [finrank_modTwo] at red lower
  have loss := rank_loss_le_log_rho L D
  omega

end GroupOptimization.GeneralDeltaIP.CapPrune
