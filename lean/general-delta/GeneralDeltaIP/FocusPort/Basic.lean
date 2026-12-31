import GeneralDeltaChallenges.FocusView
import GeneralDeltaIP.BlockSimple.Results

/-! # Rank and size of the visible readings in a block -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Relations Block Function Module
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D R : Set E}

/-- Every word zero on the block is zero at its ports. Rank-nullity
therefore bounds the second projection by the block projection. -/
theorem portRank : PortRank := by
  intro E _ U D R _
  let f := (restrictCoords (ZMod 2) (ports U D R)).comp (restrictCoords (ZMod 2) R)
  have sub : U ⊓ LinearMap.ker (restrictCoords (ZMod 2) D) ≤ U ⊓ LinearMap.ker f := by
    rintro x ⟨hx,zero⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
    exact i.property x hx (fun j hj ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨j,hj⟩)
  have left := finrank_map_add_finrank_inf_ker U f
  have right := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) D)
  have le := Submodule.finrank_mono sub
  rw [project,project,project,← Submodule.map_comp]
  change finrank (ZMod 2) (U.map f) ≤ _
  omega

theorem port_count (hr : Simplifies U R) {n : ℕ}
    (rank : finrank (ZMod 2) (project U D) ≤ n) : (ports U D R).ncard < 2^n := by
  rw [← Nat.card_coe_set_eq]
  exact (simpleBound _ hr.simple _).trans_le
    (Nat.pow_le_pow_right (by decide) ((portRank U D R hr).trans rank))

theorem portSmall (U : Space E) (D R : Set E) (hr : Simplifies U R)
    (rank : finrank (ZMod 2) (project U D) ≤ 1) : (ports U D R).Subsingleton :=
  Set.ncard_le_one_iff_subsingleton.mp (by have := port_count hr rank; omega)

end GroupOptimization.GeneralDeltaIP.Focus
