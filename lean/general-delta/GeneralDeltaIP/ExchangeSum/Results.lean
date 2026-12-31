import GeneralDeltaChallenges.ExchangeModel
import GeneralDeltaIP.ExchangeMinor.Results
import GeneralDeltaIP.DetourSub.Results
import GeneralDeltaIP.PathSum.Results

/-! # The sum of the retained step readings is the endpoint difference -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Matrix Subdivision Detour
open scoped Classical

theorem telescopes : Telescopes := by
  intro F E V J _ _ _ _ a z D f L H s inj pathsEq y hy
  obtain ⟨x,hx,kept,total⟩ := stepWord D L H f s inj y hy
  rw [pathsEq] at hx
  obtain ⟨w,rfl⟩ := hx
  refine ⟨w ∘ nodes V D f,?_,total.symm.trans (pathSum a z D w f)⟩
  rw [← kept]
  funext i
  change w (target z D (other D f i)) - w (source a D (other D f i)) = _
  rw [((ends a z D f).2.2 i).1,((ends a z D f).2.2 i).2]
  rfl

theorem sumRule : SumRule := by
  intro F E V J _ _ _ _ a z D f L H s C inj pathsEq bypass modelEq v ha hz
  let u : Survive V D f → ℚ := Pi.single v 1
  let y := obs (source a (shorten D f)) (target z (shorten D f)) (direct D f) C u
  have hy : y ∈ exchange L H f s := by
    rw [modelEq]
    exact ⟨u,rfl⟩
  obtain ⟨w,eq,total⟩ := telescopes a z D f L H s inj pathsEq y hy
  have flat : diff ℚ (first a D f) (last z D f) (u - w) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact eq
  have bypass' := subdivided a z (shorten D f) f (by simp [shorten]) bypass
  have same := constant _ _ _ bypass' (u - w)
    (fun i hi ↦ (sub_eq_zero.mp (congrFun flat ⟨i,hi⟩)).symm) (.inl (z f)) (.inl (a f))
  simp [u,ha.symm,hz.symm] at same
  change (∑ j, C j ⬝ᵥ u) = _ at total
  simpa [u,dotProduct_single,same] using total

end GroupOptimization.GeneralDeltaIP.PathExchange
