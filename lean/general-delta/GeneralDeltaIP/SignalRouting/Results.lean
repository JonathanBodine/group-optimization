import GeneralDeltaChallenges.SignalRouting
import GeneralDeltaIP.SignalGuard.Results
import GeneralDeltaIP.SignalForbidden.Results
import GeneralDeltaIP.SignalEnds.Results

/-! # Endpoint conditions in a routed occurrence table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

theorem endCondition : EndCondition := by
  intro n k S T _ P D x z
  simp only [finish,joinEnds,meets,ends,Pi.add_apply,Bool.false_eq_true,↓reduceIte,add_zero]

theorem noRouting : NoRouting := by
  intro n k S T _ P D hp good size solvesD
  obtain ⟨_,line⟩ := values P hp
  have run := guardRoute P (offset P) D.left D.right D.src D.dst line size D.first D.last
  apply forbidden P _ _ good run
  constructor
  · intro z
    obtain ⟨x,hx,out⟩ := solvesD.1 z
    exact ⟨x,(endCondition P D x z).mpr hx,out⟩
  intro x y hx hy
  exact (solvesD.2 x ((endCondition P D x 0).mp hx)).trans
    (solvesD.2 y ((endCondition P D y 0).mp hy)).symm

end GroupOptimization.GeneralDeltaIP.Signal
