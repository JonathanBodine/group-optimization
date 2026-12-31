import GeneralDeltaChallenges.ExchangeFactor
import GeneralDeltaIP.ExchangeStep.Results
import GeneralDeltaIP.Binary.Metric

/-! # Surviving steps are determined by the flux and the initial step -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Binary Module Subdivision

theorem stepRank : StepRank := by
  intro F E V _ _ _ a z D f L H
  let U := off F (Steps D) ℚ (dual L) H
  let g := original F ℚ a z D
  let h := along F ℚ D f
  let first := (LinearMap.proj 0).comp h
  let W := U ⊓ LinearMap.ker g
  have sub : W ⊓ LinearMap.ker first ≤ U ⊓ LinearMap.ker h := by
    rintro w ⟨⟨hw,zero⟩,start⟩
    refine ⟨hw,LinearMap.mem_ker.mpr ?_⟩
    funext j
    change h w j = 0
    induction j using Fin.induction with
    | zero => exact LinearMap.mem_ker.mp start
    | succ i ih =>
      have eq : h w i.castSucc - h w i.succ = 0 :=
        (internalAt a z D f w i).symm.trans (congrFun (LinearMap.mem_ker.mp zero) _)
      exact (sub_eq_zero.mp eq).symm.trans ih
  have small : finrank ℚ (W.map first) ≤ 1 := by
    simpa only [finrank_self] using (W.map first).finrank_le
  have ker := Submodule.finrank_mono sub
  have steps := finrank_map_add_finrank_inf_ker U h
  have fluxRank : finrank ℚ (U.map g) + finrank ℚ W = finrank ℚ U :=
    finrank_map_add_finrank_inf_ker U g
  have init := finrank_map_add_finrank_inf_ker W first
  change finrank ℚ (U.map h) ≤ finrank ℚ (U.map g) + 1
  omega

theorem factors : Factors := by
  intro F E V _ _ _ a z D f L H detect w hw zero
  have vanish : original F ℚ a z D w = 0 := by
    refine detect _ ⟨w,hw,rfl⟩ ?_
    intro j
    rw [internalAt a z D f w j,zero]
    simp
  funext v
  rw [rhsAt a z D f w v (.inl zero),vanish]
  simp

end GroupOptimization.GeneralDeltaIP.PathExchange
