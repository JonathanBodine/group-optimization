import GeneralDeltaChallenges.MatesTransport
import GeneralDeltaIP.MatesFill.Results
import GeneralDeltaIP.MatesBase.Results

/-! # Lifting accepted values by copying primary residuals -/

namespace GroupOptimization.GeneralDeltaIP.Mates

open Function Signal Relations
open scoped Classical

theorem liftOf (cons : Conserved) : LiftValues := by
  intro S T n m d M N D E g emb skip u t z ok
  have inj := (shores emb.toAligned).1
  obtain ⟨w,keep,copy,_⟩ := fill emb.toAligned (extend g u 0)
  have read (i : Label n) : residual E w t z (g i) = residual D u t z i := by
    have same : D.shift i = E.shift (g i) := congrArg Prod.fst (emb.same i)
    rw [residual,residual,keep,inj.extend_apply,same]
  let v : Bits (Label m) := fun i ↦ residual E w t z (home N i) + E.shift i t z
  have primaryEq (i : Label m) (h : primary N i) : v i = w i := by
    simp only [v,residual,(homeSpec N i).2.2.mpr h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have joinedV : joined N g v := by
    intro b i h
    rw [primaryEq _ ((anchors emb.toAligned).1 b i h),primaryEq _ h.1,copy b i h.2]
  have res (i : Label m) : residual E v t z i = residual E w t z (home N i) := by
    change (residual E w t z (home N i) + E.shift i t z) + E.shift i t z = _
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have pull : v ∘ g = u := by
    funext i
    have eq : residual E v t z (g i) = residual D u t z i := by
      rw [res,home]
      split
      · exact read i
      rw [← emb.paired,read]
      exact ok.1 i
    have same : D.shift i = E.shift (g i) := congrArg Prod.fst (emb.same i)
    rw [residual,residual,same] at eq
    exact add_right_cancel eq
  refine ⟨v,pull,joinedV,?_,?_⟩
  · intro i
    rw [res,res,(homeSpec N i).2.1]
  rw [cons emb skip v t z joinedV,pull]
  exact ok.2

end GroupOptimization.GeneralDeltaIP.Mates
