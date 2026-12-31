import GeneralDeltaChallenges.ExchangeTransfer
import GeneralDeltaIP.ExchangeCap.Results
import GeneralDeltaIP.ExchangeFlux.Results
import GeneralDeltaIP.RationalWallLoss.Results
import GeneralDeltaIP.Saturation.Projection
import GeneralDeltaIP.Cap.Duality

/-! # Comparing the two reductions of a pinned flux image -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Binary Module Cap Saturation Replication
open scoped Classical

theorem compare : Compare := by
  intro F E V _ _ _ a z L T H b balanced near
  have drop := (offCap (dual L) H).2.2
  rw [rho_dual] at drop
  have base : distance (modTwo (dual L)) (dual (PotentialTable.display a z T)) ≤ b := by
    rw [modTwo_dual,distance_dual]
    exact near
  rw [← canonical a z T H balanced,live,readings]
  apply (distance_map_le _ _ _).trans
  rw [add_comm]
  exact (distance_triangle _ (off F E (ZMod 2) (modTwo (dual L)) H) _).trans
    (Nat.add_le_add drop ((distance_inf_le _ _ _).trans base))

/-- The physical coordinates determine the entire rational flux image. -/
private theorem rankGraph {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
    (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F)
    (proj : copies L Sum.inr = Subdivision.tension ℚ a z) :
    finrank ℚ (readings a z (dual L) H) = finrank ℚ (copies (off F E ℚ (dual L) H) Sum.inl) := by
  let R := readings a z (dual L) H
  have zero : R ⊓ LinearMap.ker (side F V ℚ) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,hk⟩
    exact graph a z L H proj hx R.zero_mem ((LinearMap.mem_ker.mp hk).trans (map_zero _).symm)
  have h := finrank_map_add_finrank_inf_ker R (side F V ℚ)
  rw [zero,finrank_bot,add_zero] at h
  refine h.symm.trans ?_
  unfold R readings
  rw [← Submodule.map_comp]
  rfl

theorem rankControl : RankControl := by
  intro F E V _ _ _ a z L H proj
  let Y := off F E ℚ (dual L) H
  constructor
  · have bound : rho Y ≤ rho L := ((offCap (dual L) H).1).trans_eq (rho_dual L)
    obtain ⟨le,loss⟩ := RationalWall.projectionLoss Y (Sum.inl : F → F ⊕ E) Sum.inl_injective
    rw [distance_of_le le,finrank_modTwo] at loss
    have cost := Nat.sub_le_iff_le_add'.mp (loss.trans (Nat.log_mono_right bound))
    refine (rankGraph a z L H proj).trans_le (cost.trans (Nat.add_le_add_right ?_ _))
    have small := Submodule.finrank_map_le (side F V (ZMod 2)) (live a z (dual L) H)
    rw [live,← Submodule.map_comp] at small
    exact small
  intro S
  have sub : live a z (dual L) H ≤ modTwo (readings a z (dual L) H) := parity a z Y
  exact (Submodule.finrank_mono (project_mono sub S)).trans (finrank_project_modTwo_le _ S)

end GroupOptimization.GeneralDeltaIP.PathExchange
