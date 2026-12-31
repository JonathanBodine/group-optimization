import GeneralDeltaChallenges.CliqueNoThrough
import GeneralDeltaIP.CliqueThroughSlots.Results
import GeneralDeltaIP.CliqueFoldList.Results
import GeneralDeltaIP.CliqueExclusion.Results

/-! # A bounded matching also for optional through gains

A two-contact cell now needs just one elementary folded word.
There is no need to combine three different sections. We give the
same list three times to the common forest theorem.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem throughExclusion : ThroughExclusion := by
  intro D k two
  obtain ⟨n,large,impossible⟩ := noDoubles D k two
  refine ⟨3*n+3*n,by omega,?_⟩
  intro E M _ _ _ _ l U A W Q tag f g R O β cap disp clear dis sep extra
  obtain ⟨w,r,allowed,root,C,J,q,p,pat⟩ :=
    extraPattern _ _ (3*n) (fun _ _ _ ↦ ⟨0,Or.inl rfl⟩) extra
  choose h P slot rel bits using throughSlots U A W Q tag f g R O β r w disp clear dis root allowed
  have eq : dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g := by rw [disp.extra,disp.visible]
  obtain ⟨X,list⟩ := foldList U A tag f g R O r h eq disp.cells.1 sep
    (fun i ↦ ⟨_,_,rel i⟩)
  let c (z : Wire (inners (boundary A tag f) R) r) := h z.val.1 z.target
  have sum (z) : ∑ _ : Fin 3, c z β = Wire.bit w z := by
    rw [Fin.sum_univ_three,CharTwo.add_self_eq_zero,zero_add]
    exact bits _ _ z.property.1 z.property.2
  obtain ⟨_,V,double⟩ := tripleMinor (fun _ ↦ center U X) _ _ (fun _ ↦ c) β _ C J q p
    (fun _ ↦ list) sum pat
  exact impossible _ (pinCap _ D V (pinCap _ D X cap)) double

end GroupOptimization.GeneralDeltaIP.Clique
