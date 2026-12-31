import GeneralDeltaChallenges.BrickModel
import GeneralDeltaIP.BrickHeight.Results
import GeneralDeltaIP.QuotientPieces.Results
import GeneralDeltaIP.TangleClosure.Results

/-! # Connected quotient blocks small for the wall tangle -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Block

theorem quotientModel : Quotient := by
  intro E _ R r d j high reg inj eq
  have orient := (wallTangle R r 10 d j (by decide) high inj eq).1
  obtain ⟨L,C,M,_,inst,t,p,s,f,pol,part,refines,_,clean,order,shows,_,graphic⟩ :=
    QuotientDevice.connectedGraph R _ reg orient
  refine ⟨M,inst,L,p,s,f,pol,fun c ↦ ⟨order c,?_⟩,clean,shows,graphic⟩
  rcases (fiber p c).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · rw [empty]
    exact orient.empty
  have sub : fiber p c ⊆ fiber t (t x) :=
    fun y hy ↦ refines y x ((show p y = c from hy).trans (show p x = c from hx).symm)
  refine le_trans (Set.ncard_le_ncard ?_) (part (t x)).2
  rintro i ⟨y,hi,hy⟩
  exact ⟨y,hi,sub hy⟩

end GroupOptimization.GeneralDeltaIP.Brick
