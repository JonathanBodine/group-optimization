import GeneralDeltaIP.CliqueLimit.Minors
import GeneralDeltaIP.CliqueDet.Results
import GeneralDeltaIP.CliqueExtract.Results
import GeneralDeltaIP.CliqueTwoStar.Results

/-! # Bounded size of two stars with a common long column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem finitePattern : FinitePattern := by
  rintro P ⟨s,u,v,w,d,f,⟨t,hs⟩,hu,hv,hw,hd,hf,h⟩
  by_cases same : d = f
  · subst f
    exact Limit.equal (P := P) borderDet hs hu hv hw hd fun _ _ ↦ Limit.border h (by omega)
  by_cases hd' : d = 0
  · have nz : f ≠ 0 := fun h0 ↦ same (hd'.trans h0.symm)
    exact Limit.unequal (P := P) stepDet hf hd (Ne.symm same) nz fun n _ ↦
      (Limit.steps h (k := n+1) (by omega)).2
  exact Limit.unequal (P := P) stepDet hd hf same hd' fun n _ ↦
    (Limit.steps h (k := n+1) (by omega)).1

theorem chartLimit : ChartLimit := by
  intro P
  obtain ⟨h,hh⟩ := extract P (2 * (P.card * P.card + P.card + 2)) (by omega)
  exact ⟨h,fun A a x r q grid star ↦ le_of_not_gt fun large ↦
    finitePattern P (hh A a x r q grid star large)⟩

theorem twoStar : TwoStar := twoStar_of_chart chartLimit

end GroupOptimization.GeneralDeltaIP.Clique
