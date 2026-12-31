import GeneralDeltaChallenges.RationalWallLift
import GeneralDeltaIP.Replication.Read
import GeneralDeltaIP.Saturation.RankLoss

/-! # Rank loss on restriction to a list of coordinates -/

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Binary Cap Module Replication Saturation

private theorem rank_on_range {E I K : Type} [Field K] (U : Submodule K (E → K))
    (f : I → E) : finrank K (copies U f) = finrank K (project U (Set.range f)) := by
  let g : I → Set.range f := Set.rangeFactorization f
  have onto : Function.Surjective g := Set.rangeFactorization_surjective
  have eq : copies (project U (Set.range f)) g = copies U f := by
    change copies (copies U (Subtype.val : Set.range f → E)) g = _
    rw [copies_comp]
    rfl
  rw [← eq]
  exact (Submodule.equivMapOfInjective _ (read_injective onto) _).finrank_eq.symm

/-- Repeated coordinates do not increase the loss either. -/
theorem projectionLoss_le {E I : Type} [Fintype E] [Fintype I]
    (L : Submodule ℚ (E → ℚ)) (f : I → E) :
    distance (copies (modTwo L) f) (modTwo (copies L f)) ≤ Nat.log 2 (rho L) := by
  rw [distance_of_le (copies_modTwo_le f L),finrank_modTwo,rank_on_range,rank_on_range]
  exact rank_loss_le_log_rho L (Set.range f)

theorem projectionLoss : ProjectionLoss :=
  fun L f _ ↦ ⟨copies_modTwo_le f L,projectionLoss_le L f⟩

end GroupOptimization.GeneralDeltaIP.RationalWall
