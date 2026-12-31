import GeneralDeltaChallenges.DisplayRoute
import GeneralDeltaIP.DisplayProduct.Results
import GeneralDeltaIP.FindDisplay.Convert
import GeneralDeltaIP.CenterPrice.Results
import GeneralDeltaIP.Comparison.Consequences

/-! # What remains after computing the clean centers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open Gain

private theorem smallLeaf {t n : ℕ} {L : Rational n} {y} (h : leaf (nucleus t) n L y) :
    rho L ≤ t+1 := by
  rcases h with ⟨rfl,_⟩|⟨z,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,low,_,_⟩,_⟩
  · have bot : L = ⊥ := eq_bot_iff.mpr fun x _ ↦ funext fun i ↦ Fin.elim0 i
    rw [bot,rho_bot]
    omega
  unfold score at low
  omega

theorem productCap : ProductCap := by
  intro t h
  induction h with
  | zero =>
    intro n L y h
    simpa [capLimit] using smallLeaf (t := t) h
  | succ h ih =>
    intro n L y data
    have det : capLimit t (h+1) = capLimit t h * capLimit t h := by
      rw [capLimit,capLimit,pow_succ,mul_two,pow_add]
    rcases data with l|⟨X,V,Y,a,b,rfl,hv,hy,_⟩
    · exact (smallLeaf l).trans (Nat.le_self_pow (by positivity : 2^(h+1) ≠ 0) _)
    rw [det,joinCap]
    exact Nat.mul_le_mul (ih _ _ _ hv) (ih _ _ _ hy)

theorem centerRoute : CenterRoute := fun D g a h ↦
  centerPrice D g a (convertPricing _ _ _ _ (prepare D a) h)

theorem productRoute : ProductRoute := fun h ↦
  afterComparison (fun D hd a ↦ (centerRoute D D a (h D hd a)).narrow)

end GroupOptimization.GeneralDeltaIP.DisplayTree
