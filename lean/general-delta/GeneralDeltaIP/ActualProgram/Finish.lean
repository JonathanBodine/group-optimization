import GeneralDeltaChallenges.ActualProgram
import GeneralDeltaIP.ActualChosen.Results
import GeneralDeltaIP.ActualRestrict.Results

/-! # Sufficiency of the computed preliminary signs and vertex set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision

variable {N m p r b D k d : ℕ}
    {H : Matrix (Fin r) (Fin N) ℤ} {a z : Fin N → Fin m}
    {A : Matrix (Fin N) (Fin m) ℤ} {B : Fin b → Fractions N}

theorem finishList : FinishList := by
  intro N m p r b D k d H a z B A good pre s sel
  obtain ⟨S,hit⟩ := pre.shape
  obtain ⟨thinStar,support⟩ := Actual.restrict (p := p) a z S A hit
  have sparse : ∀ w ∈ listed B, w ∈ dual (Cap.rowSpace H) ∧ thin A w d :=
    fun w hw ↦ ⟨(good w hw).1,(thinStar w).trans (good w hw).2⟩
  have ok := selectionSound A _ (listed B) pre.simple pre.near pre.gap sparse s sel
  exact ⟨p,s,_,rfl,sel.1,support s ok.simple ok.root,ok⟩

end GroupOptimization.GeneralDeltaIP.Actual
