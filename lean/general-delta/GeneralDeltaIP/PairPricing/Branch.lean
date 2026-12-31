import GeneralDeltaChallenges.PairPricing
import GeneralDeltaIP.BranchCode.Offer

/-! # The two complementary targets of one branch -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Duo

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def aim (J : Base) (j : Fin J.L.m) : Bool → J.L.G
  | false => J.L.e j
  | true => J.L.r - J.L.e j

variable (J : Base) (A : Duo J.n)

def request (u : ∀ d, Fin (A.part d).h → ℤ) (j : Fin J.L.m) (d : Bool) : Base :=
  ⟨J.n,(A.part d).h,(A.part d).T,u d,{ J.L with r := aim J j d },(A.part d).extra⟩

def Reads (u : ∀ d, Fin (A.part d).h → ℤ) : Prop :=
  ∀ x, J.T *ᵥ x = J.f → ∀ d, (A.part d).T *ᵥ x = u d

def Offer (I : Box J.n) (c : Fin J.n → ℤ) (j : Fin J.L.m) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, J.feasible I x ∧ label J.L.γ (A.keep false x) = J.L.e j) ∨
  ∃ x, out = withResult (.integerVector x) ∧ J.feasible I x ∧
    ∀ y, J.feasible I y → label J.L.γ (A.keep false y) = J.L.e j → c ⬝ᵥ x ≤ c ⬝ᵥ y

end GroupOptimization.GeneralDeltaIP.Gain.Duo
