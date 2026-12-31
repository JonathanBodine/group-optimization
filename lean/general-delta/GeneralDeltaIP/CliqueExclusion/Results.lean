import GeneralDeltaIP.CliqueExclusion.Patterns
import GeneralDeltaIP.CliqueArmLists.Results
import GeneralDeltaIP.CliqueTripleMinor.Results

/-! # Every scalar arm network excludes large extra matchings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem exclusion : Exclusion := by
  intro D k two
  obtain ⟨n,large,impossible⟩ := noDoubles D k two
  refine ⟨3*n+3*n,by omega,?_⟩
  intro E M _ _ _ _ l U A W Q tag f g β σ F cap disp sys extra
  obtain ⟨w,r,allowed,root,C,J,q,p,pat⟩ :=
    extraPattern _ _ (3*n) (fun i x _ ↦ ⟨σ i x,Or.inl rfl⟩) extra
  obtain ⟨P,h,lists,bits⟩ :=
    armLists U A W Q tag f g β σ F w r disp sys allowed root
  obtain ⟨t,X,double⟩ := tripleMinor _ _ _ h β _ C J q p lists bits pat
  exact impossible _ (pinCap _ D X (pinCap _ D (P t) cap)) double

end GroupOptimization.GeneralDeltaIP.Clique
