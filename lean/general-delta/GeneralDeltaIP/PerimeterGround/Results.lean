import GeneralDeltaChallenges.PerimeterFill
import GeneralDeltaIP.PerimeterHue.Results

/-! # Joining the open rows and grounded ends to one common rectangle -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Tracks

theorem freeTie : FreeTie := by
  intro E V J a z N A s t f u c sheet sched cuts
  let S := zone (layer s A) (hue A u c s t) none
  let G := box s t (A+1) (A+4) 1 N
  have wide := sheet.wide
  have long := sheet.long
  have sub : G ⊆ S := by
    rintro y ⟨left,right,_,_⟩
    exact ⟨right,by simp [hue,show ¬ s y ≤ A by omega]⟩
  obtain ⟨o,so,to'⟩ := sheet.full (A+1) 1 (by omega) (by omega) le_rfl (by omega)
  have root : o ∈ G := ⟨so.ge,by omega,to'.ge,by omega⟩
  refine ⟨⟨o,sub root⟩,?_⟩
  intro w flat
  have ground (y) (hy : y ∈ G) : w y = w o :=
    sheet.rect (A+1) (A+4) 1 N (by omega) (by omega) le_rfl le_rfl long le_rfl w
      (fun e l r ↦ flat e (sub l) (sub r)) y hy o root
  have free (v) (sv : s v ≤ A) (op : openRow u (t v)) : w v = w o := by
    obtain ⟨depth,lo,hi⟩ := sheet.bounds v
    obtain ⟨l,start,lv,vl,bound,rows⟩ := openInterval N u sched long _ lo hi op
    have clear : box s t 1 (A+4) l (l+3) ⊆ S := by
      rintro y ⟨_,sy,yl,yh⟩
      exact ⟨sy,vacant sched (rows _ yl yh)⟩
    obtain ⟨y,sy,ty⟩ := sheet.full (A+1) l (by omega) (by omega) start (by omega)
    refine Eq.trans ?_ (ground y ⟨sy.ge,by omega,by omega,by omega⟩)
    exact sheet.rect 1 (A+4) l (l+3) le_rfl (by omega) le_rfl start le_rfl bound w
      (fun e h k ↦ flat e (clear h) (clear k)) v ⟨depth,by omega,lv,vl⟩
      y ⟨by omega,by omega,ty.ge,by omega⟩
  have same (v) (hv : v ∈ S) : w v = w o := by
    by_cases small : s v ≤ A
    · by_cases op : openRow u (t v)
      · exact free v small op
      unfold openRow at op
      push Not at op
      obtain ⟨i,hit⟩ := op
      have none : hue A u c s t v = none := hv.2
      rcases hit with atEnd|body
      · have bit : c i (s v) = i.2 := by
          by_contra bad
          rw [endHue _ _ _ _ _ _ sched v i small atEnd,ite_eq_right bad] at none
          contradiction
        have step := exitRow a z N A s t f u c sheet sched i (cuts i) v small atEnd w
        rw [none] at step
        obtain ⟨y,_,eq,sy,ty⟩ := step flat
        rw [bit] at ty
        obtain ⟨_,_,_,_,_,_,_,openNext⟩ := lengths _ _ sched i
        exact eq.trans (free y sy (ty.symm ▸ openNext))
      have marked := (hueEq N A u c s t sched v i).mpr ⟨small,.inl body⟩
      exact (Option.some_ne_none _ (marked.symm.trans none)).elim
    exact ground v ⟨by omega,hv.1,(sheet.bounds v).2⟩
  exact fun v hv y hy ↦ (same v hv).trans (same y hy).symm

end GroupOptimization.GeneralDeltaIP.Perimeter
