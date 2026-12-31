import GeneralDeltaChallenges.MatesEncode
import GeneralDeltaIP.MatesDefect.Results
import GeneralDeltaIP.MatesWeights.Results

/-! # Equations for the common values on the pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem describe : Describe := by
  intro S T _ _ n d P M small
  obtain ⟨U,size,members⟩ := encodable P M
  obtain ⟨w,skip,eq⟩ := weights M U (size.trans small)
  have same (x) (hx : defect P M x = 0) : paired M (ends P x 0) := by
    intro i
    have z : ends P x 0 i + ends P x 0 (M.mate i) = 0 :=
      congrFun (congrArg Prod.fst hx) i
    exact (by decide : ∀ a b : ZMod 2, a+b = 0 → b = a) _ _ z
  refine ⟨w,skip,fun y ↦ ?_⟩
  rw [eq,members]
  constructor
  · rintro ⟨agree,x,hx,h⟩
    refine ⟨x,hx,funext fun i ↦ ?_⟩
    by_cases hp : primary M i
    · exact congrFun h ⟨i,hp⟩
    rw [← same x hx i,← agree i]
    exact congrFun h ⟨M.mate i,((firstSide M).1 i).mpr hp⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨same x hx,x,hx,rfl⟩

end GroupOptimization.GeneralDeltaIP.Mates
