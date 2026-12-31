import GeneralDeltaIP.ConsoleRoad.Results
import GeneralDeltaIP.SignalForbidden.Results

/-! # Closing the schedule and eliminating the extra totals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem conflict : Conflict := by
  rintro n E C S T _ _ P q valid D ⟨response,unique⟩ ⟨G,real,fixed,iff⟩
  apply forbidden P (start P q) G valid real.1
  have finishIff (x : Bits (Rows (n+1) E)) (z : Bits T) :
      finish (start P q) G x z ↔
        extras x = 0 ∧ Anchors.agrees D (ends (road P q) (sites x) z) := by
    have hz : extras (start P q x z) = 0 := rfl
    have he : extras (start P q x z + x) = extras x := by
      funext i
      change 0 + x (.inr i) = _
      exact zero_add _
    constructor
    · intro ok
      have h := he.symm.trans ((fixed _ _ _ _ ok).trans hz)
      refine ⟨h,?_⟩
      rw [← (endpoints P q x z h).1]
      exact (iff _ _ _ _ hz (he.trans h)).mp ok
    · rintro ⟨h,checks⟩
      apply (iff _ _ _ _ hz (he.trans h)).mpr
      rwa [(endpoints P q x z h).1]
  constructor
  · intro z
    obtain ⟨x,ok,out⟩ := response z
    let y : Bits (Rows (n+1) E) := Sum.elim x 0
    refine ⟨y,(finishIff _ _).mpr ⟨rfl,ok⟩,?_⟩
    exact (endpoints P q y z rfl).2.trans out
  intro x y h₁ h₂
  obtain ⟨x₁,x₂⟩ := (finishIff x 0).mp h₁
  obtain ⟨y₁,y₂⟩ := (finishIff y 0).mp h₂
  funext i
  cases i with
  | inl j => exact congrFun ((unique _ x₂).trans (unique _ y₂).symm) j
  | inr j => exact congrFun (x₁.trans y₁.symm) j

end GroupOptimization.GeneralDeltaIP.Console
