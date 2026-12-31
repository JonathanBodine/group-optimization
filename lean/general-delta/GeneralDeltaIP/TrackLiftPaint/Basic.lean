import GeneralDeltaChallenges.TrackLiftPaint
import GeneralDeltaIP.TrackChoices.Results

/-! # Preserving the painted set while choosing cuts on the paths -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Switch Subdivision

theorem liftPaint_of_pull (lift : PullPaint) : LiftPaint := by
  rintro E V J a z D S x iso ⟨covered,c,paint,ends⟩
  -- Record membership separately because a ground color need not imply membership.
  let q (b : PairIndex J → Bool) (v : V) := (v ∈ S,c b v)
  let l (i : PairIndex J) (b : Bool) := (True,if b then some i else none)
  have matchBoth : MatchEnds a z D x q l := by
    refine ⟨fun b v off ↦ Prod.ext rfl (ends.1 b v off),?_,?_⟩
    · intro b i v eq
      have inside := covered i
      rw [eq] at inside
      exact Prod.ext (eq_true inside) (ends.2.1 b i v eq)
    intro b i e j eq
    have inside := covered i
    rw [eq] at inside
    change a e ∈ S ∧ z e ∈ S at inside
    rcases ends.2.2 b i e j eq with ⟨ha,hz⟩|⟨ha,hz⟩
    · exact .inl ⟨Prod.ext (eq_true inside.1) ha,Prod.ext (eq_true inside.2) hz⟩
    exact .inr ⟨Prod.ext (eq_true inside.1) ha,Prod.ext (eq_true inside.2) hz⟩
  obtain ⟨cuts,fixed,chosen⟩ := pathChoices a z D x q l iso matchBoth
  let base := fun _ : PairIndex J ↦ false
  let p (b) := pull a z D (cuts b)
  have inside (b i) : p b (x i) ∈ S :=
    of_eq_true (congrArg Prod.fst (chosen b i))
  have same (b) : p b ⁻¹' S = p base ⁻¹' S := by
    ext v
    by_cases hit : v ∈ Set.range x
    · obtain ⟨i,rfl⟩ := hit
      exact iff_of_true (inside b i) (inside base i)
    exact Iff.of_eq (congrArg Prod.fst (fixed b v hit))
  refine ⟨cuts base,?_,fun b ↦ c b ∘ p b,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact inside base i
  · intro b
    rw [← same b]
    exact lift a z D _ S _ (paint b)
  · exact fun b v off ↦ congrArg Prod.snd (fixed b v off)
  exact fun b i ↦ congrArg Prod.snd (chosen b i)

end GroupOptimization.GeneralDeltaIP.Tracks
