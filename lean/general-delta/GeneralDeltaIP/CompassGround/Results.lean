import GeneralDeltaChallenges.CompassRead
import GeneralDeltaIP.MarkLayout.Cost

/-! # The cost of setting a set of vertex potentials to zero -/

namespace GroupOptimization.GeneralDeltaIP.Compass

open Binary Relations Replication Clique Module
open scoped Classical

theorem groundCost : GroundCost := by
  intro E J V _ _ _ U i a b D sub
  have cost : distance (Block.center (⊤ : Space V) D) ⊤ ≤ D.ncard := by
    rw [distance_of_le le_top,Block.center,
      ← finrank_map_add_finrank_inf_ker (⊤ : Space V) (restrictCoords (ZMod 2) D),
      Nat.add_sub_cancel]
    apply (Submodule.finrank_le _).trans
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have le : U ≤ (LinearMap.range (cuts a b)).comap (read (ZMod 2) i) :=
    fun x hx ↦ sub ⟨x,hx,rfl⟩
  have image := (distance_map_le _ _ (cuts a b)).trans cost
  rw [Submodule.map_top] at image
  have pull := (Mark.distance_comap (read (ZMod 2) i) _ _).trans image
  have bound := (distance_inf_le _ _ U).trans pull
  rw [inf_eq_right.mpr le,inf_comm,distance_comm] at bound
  exact bound

end GroupOptimization.GeneralDeltaIP.Compass
