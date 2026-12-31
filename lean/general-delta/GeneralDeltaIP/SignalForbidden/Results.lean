import GeneralDeltaIP.SignalEvaluate.Results
import GeneralDeltaIP.SignalSquare.Results

/-! # Uniqueness at zero rules out silent realizations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

theorem forbidden : Forbidden := by
  rintro R C S T _ _ P o F good ⟨I,J,iI,iJ,M,used,spec,uniq⟩ ⟨sol,only⟩
  have : Nonempty I := used rfl
  let B := table P M.row M.col M.time M.test
  have detectsB : detects B.entry := by
    intro w van
    have ok (v : Bits I) (ker : evaluate B.entry v = 0) :
        runs P o M (collect M.row v) 0 (o (collect M.row v) 0) (o (collect M.row v) 0 + collect M.row v) v := by
      rw [closed]
      refine ⟨rfl,fun j ↦ ?_⟩
      change evaluate B.entry v j = _
      rw [ker,Pi.zero_apply,zero_dotProduct]
    have h₁ := ok w van
    have h₂ := ok 0 (by ext j; simp [evaluate])
    have eq := only (collect M.row w) (collect M.row 0) ((spec _ _ _ _).mpr ⟨w,h₁⟩) ((spec _ _ _ _).mpr ⟨0,h₂⟩)
    rw [eq] at h₁
    exact uniq _ _ _ _ _ _ h₁ h₂
  apply noSilent B (good M.row M.col M.time M.test) detectsB
  intro t
  let z : Bits T := Pi.single t 1
  obtain ⟨x,works,quiet⟩ := sol z
  obtain ⟨w,hw⟩ := (spec _ _ _ _).mp works
  obtain ⟨rfl,tests⟩ := (closed _ _ _ _ _ _).mp hw
  refine ⟨w,funext fun j ↦ ?_,?_⟩
  · change evaluate B.entry w j = P.feed (M.col j) t
    exact (tests j).trans (by simp [z])
  · rw [collectEval] at quiet
    exact quiet

end GroupOptimization.GeneralDeltaIP.Signal
