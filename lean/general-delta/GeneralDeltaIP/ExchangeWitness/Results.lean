import GeneralDeltaChallenges.ExchangeModel
import GeneralDeltaIP.ExchangeStep.Results
import GeneralDeltaIP.Saturation.Basis

/-! # Integral witnesses for the detection of an odd vertex charge -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Subdivision Saturation
open scoped Classical

private theorem integral_flux {E V F : Type} [Fintype E]
    (a z : E → V) (x : F ⊕ E → ℤ) (v : V) :
    ∃ k : ℤ, ∀ (K : Type) [Field K],
      flux F K a z (fun i ↦ (x i : K)) (.inr v) = (k : K) := by
  refine ⟨∑ e, x (.inr e) * ((if z e = v then 1 else 0) - (if a e = v then 1 else 0)),?_⟩
  intro K _
  simp [flux,apply_ite Int.cast]

theorem witness : Witness := by
  rintro F E V J _ _ _ _ a z D f L H s C rows v ha hz ⟨_,⟨y,hy,rfl⟩,odd⟩
  obtain ⟨x,hx,rfl⟩ := mem_modTwo.mp hy
  obtain ⟨k,hk⟩ := integral_flux (source a D) (target z D) x (nodes V D f v)
  refine ⟨fun j ↦ x (.inr (onPath D f (s j))),-k,?_,?_⟩
  · rw [Int.cast_neg,neg_ne_zero,← hk]
    exact odd
  let w (i : F ⊕ Steps D) := (x i : ℚ)
  change (∑ j, along F ℚ D f w (s j) * C j v) = _
  rw [← rows w hx v,rhsAt a z D f w v (.inr ⟨ha,hz⟩),Int.cast_neg]
  exact congrArg Neg.neg (hk ℚ)

end GroupOptimization.GeneralDeltaIP.PathExchange
