import GeneralDeltaIP.OrientedCrossing.Results
import GeneralDeltaIP.OrientedShared.Results

/-! # The gap test for a moving column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem gapOrder : GapOrder := gapOrderOf sideTest

private theorem oppositeSeen {A : Study X h k} {P : Model A} {i c : Role A}
    (hit : hits P i c) (b : Bool) (a : ZMod 2) :
    a ≠ seen P i c b ↔ a = seen P i c (!b) := by
  have bit : ∀ x y u : ZMod 2, x ≠ y → (u ≠ x ↔ u = y) := by decide
  cases b
  · exact bit _ _ _ hit
  exact bit _ _ _ (Ne.symm hit)

theorem changeTest : ChangeTest := by
  intro X h k A P obs loc i j b d pass c
  have src := firstFace obs i b d pass.1
  have rj := (passOrder _ _ _ _ pass).1
  have dst := firstFace obs j b d rj
  let a := face P i (!b)
  let e := face P j b
  have opp : a = !face P i b := by cases b <;> simp [a,face]
  have fixed : ∀ᶠ x in A.G.one,
      (!entry (A.world x) d (i.idx x)) = a ∧ entry (A.world x) d (j.idx x) = e ∧
      val (A.world x) (i.idx x) a (c.idx x) = reading P.inner i c a ∧
      val (A.world x) (j.idx x) e (c.idx x) = reading P.inner j c e := by
    filter_upwards [src,dst,obs.diag i c a,obs.diag j c e] with x hi hj u v
    exact ⟨(congrArg Bool.not hi).trans opp.symm,hj,u,v⟩
  have test (hj : hits P j c) :
      reading P.inner j c e ≠ seen P j c b ↔ toward P b c j := by
    have h := sideTest obs j c (!b) hj
    rw [Bool.not_not] at h
    rw [oppositeSeen hj, (sideOrder obs b).1]
    exact h
  constructor
  · intro change
    obtain ⟨u,v⟩ := crossing obs pass change
    obtain ⟨hi,ei⟩ := braced obs i c b d u
    obtain ⟨hj,ej⟩ := braced obs j c b d v
    refine ⟨hi,(sideTest obs _ _ b hi).mp ?_,(test hj).mp ?_⟩ <;>
      obtain ⟨x,diff,g,il,jl,h₁,h₂,h₃,h₄⟩ :=
        (change.and (pass.2.2.and (ei.and (ej.and fixed)))).exists <;>
      unfold Changes at diff <;> rw [h₁,h₂] at diff <;>
      obtain ⟨l,r⟩ := (switched _ d _ _ _ a e g.2.1.2.1 (g.2.1.2.2 _ _)).mp diff
    · exact h₃.symm.trans (((cutLaw _ _ _ _ _).1.mpr l).trans il)
    rw [g.2.1.2.1] at r
    rw [← h₄,← jl]
    exact (cutLaw _ _ _ _ _).2.mpr r
  rintro ⟨hi,u,v⟩
  have align := (gapOrder obs loc i j b d pass).1
  have hj : hits P j c := by
    rw [(hit obs _ _).1,← (show (outer P).jump i = (outer P).jump j from align)]
    exact (hit obs _ _).1.mp hi
  have ei := (braced obs _ _ _ _ (detected obs _ _ _ _ pass.1 hi)).2
  have ej := (braced obs _ _ _ _ (detected obs _ _ _ _ rj hj)).2
  filter_upwards [pass.2.2,ei,ej,fixed] with x g il jl vals
  obtain ⟨h₁,h₂,h₃,h₄⟩ := vals
  rw [g.2.1.2.1] at il
  have readI : reading P.inner i c a = seen P i c b := (sideTest obs i c b hi).mpr u
  unfold Changes
  rw [h₁,h₂,h₃,h₄,readI,← il,jl]
  exact Ne.symm ((test hj).mpr v)

end GroupOptimization.GeneralDeltaIP.Oriented
