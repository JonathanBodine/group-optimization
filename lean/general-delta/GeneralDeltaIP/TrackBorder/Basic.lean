import GeneralDeltaChallenges.TrackPaint
import GeneralDeltaIP.TrackSimple.Results
import GeneralDeltaIP.TrackDrop.Results

/-! # Folding a painted exterior to the ground vertex -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Switch Relations
open scoped Classical

theorem paintedBorder_of_graph (graph : StripGraph) : PaintedBorder := by
  rintro E V J _ _ a z X S x h dis guard ⟨sub,c,paint,fixed,chosen⟩
  let W := Option {v : V // v ∉ S}
  let q : V → W := fun v ↦ if h : v ∈ S then none else some ⟨v,h⟩
  have shrink : Shrink q S none := by
    refine ⟨?_,?_,?_⟩
    · rintro (_|v)
      · obtain ⟨v,hv,_⟩ := (paint (fun _ ↦ false)).used none
        exact ⟨v,by simp [q,hv]⟩
      exact ⟨v.val,by simp [q,v.property]⟩
    · intro v
      by_cases hv : v ∈ S <;> simp [q,hv]
    intro v hv u eq
    change v ∉ S at hv
    by_cases hu : u ∈ S
    · simp [q,hv,hu] at eq
    simp only [q,dite_eq_right hv,dite_eq_right hu] at eq
    exact congrArg Subtype.val (Option.some.inj eq)
  obtain ⟨F,fin,l,r,quot⟩ := simplify a z q
  let bits (b : Bits (PairIndex J)) := fun i ↦ decide (b i ≠ 0)
  let u := fun b ↦ color S q (c (bits b))
  refine ⟨F,W,fin,inferInstance,l,r,none,q,u,?_,
    dropGuard a z q l r X S none h shrink quot dis guard,?_,?_,?_,?_⟩
  · exact fun v hv ↦ shrink.2.2 v (Set.disjoint_left.mp dis hv)
  · exact fun b ↦ graph a z l r none S q _ shrink quot (paint (bits b))
  · intro b
    funext v
    by_cases hv : v ∈ S
    · cases eq : c (bits b) v <;> simp [u,color,hv,eq,fold,(shrink.2.1 v).mpr hv]
    simp [u,color,hv,fold]
  · intro b v off
    simp only [u,color,fixed _ v off]
  intro b i
  have inside := sub (Set.mem_range_self i)
  by_cases bit : b i = 0 <;>
    simp [u,color,inside,chosen,bits,bit,(shrink.2.1 _).mpr inside]

end GroupOptimization.GeneralDeltaIP.Tracks
