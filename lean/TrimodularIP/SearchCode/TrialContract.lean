import TrimodularChallenges.Trials
import TrimodularIP.SearchCode.Inner
import TrimodularIP.SearchCode.Uniform

/-! # The certified outcomes of the two trial procedures -/

namespace GroupOptimization.TrimodularIP

open UnitBox

theorem innerPriceTest : InnerPriceTest := by
  intro T _
  obtain ⟨program,d,e,run⟩ := timedInnerPriceSearch T
  refine ⟨program,d,e,?_⟩
  intro m n X w t u v B D a γ L U V F z input hfull hminor hq hv hb hd hm hl hz hy
  let I : InnerInput T := ⟨m,n,X,w,t,u,v,B,D,a,γ,L,⟨hfull,hminor⟩,
    hq,hv,hb,hd,hm,hl,hz,fun y hs hr hc ↦ by
      obtain ⟨x,_,hx⟩ := hy y hs hr hc
      exact ⟨x,hx⟩⟩
  obtain ⟨cost,out,exec,calls,time,bits,r,he,ok⟩ := run I
  refine ⟨cost,out,exec,calls,time,bits,?_⟩
  rcases r with _ | (x|α)
  · exact Or.inr (Or.inr ⟨he,ok.1,fun R hR hT ↦ ok.2 R hR (Or.inl hT)⟩)
  · exact Or.inl ⟨x,he,ok⟩
  exact Or.inr (Or.inl ⟨α,he,ok⟩)

theorem thresholdTrial : ThresholdTrial := by
  obtain ⟨program,h⟩ := uniformTests
  refine ⟨program,fun bound ↦ ?_⟩
  obtain ⟨d,e,run⟩ := h bound
  refine ⟨d,e,?_⟩
  intro m n X w t T hT hb hr hm
  obtain ⟨cost,out,exec,calls,time,bits,b,he,yes,ok⟩ := run X w t T hT hb hr hm
  refine ⟨cost,out,exec,calls,time,bits,b,he,?_,fun R hR lo ↦ ⟨ok R hR (Or.inl lo),yes⟩⟩
  exact fun hno hx ↦ Bool.false_ne_true (hno.symm.trans (yes hx))

end GroupOptimization.TrimodularIP
