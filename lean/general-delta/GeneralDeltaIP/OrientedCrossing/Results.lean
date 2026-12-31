import GeneralDeltaChallenges.OrientedTest
import GeneralDeltaIP.OrientedGap.Results
import GeneralDeltaIP.OrientedSideTest.Results

/-! # Exactly the columns of intervening lines change across a gap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k} {P : Model A} {i j c : Role A} {b d : Bool}

theorem crossing (obs : observes A P) (h : passage i j b d)
    (change : ∀ᶠ x in A.G.one, Changes (A.world x) d (i.idx x) (j.idx x) (c.idx x)) :
    brace i c b d ∧ brace j c b d := by
  have src := firstFace obs i b d h.1
  obtain ⟨rj,_,_⟩ := passOrder _ _ _ _ h
  have dst := firstFace obs j b d rj
  let l := face P i (!b)
  let r := face P j b
  have cuts : ∀ᶠ x in A.G.one, let F := A.world x
      pos F d (i.idx x) l < cut F d (track F (i.idx x)) (c.idx x) ∧
      cut F d (track F (i.idx x)) (c.idx x) < pos F d (j.idx x) r := by
    filter_upwards [change,src,dst,h.2.2] with x diff a e gap
    have opp : face P i (!b) = !face P i b := by cases b <;> simp [face]
    unfold Changes at diff
    rw [a,e,← opp] at diff
    exact (switched _ d _ _ _ l r gap.2.1.2.1 (gap.2.1.2.2 _ _)).mp diff
  exact ⟨enclose i i j c b d l r h.1 h.2.1 (cuts.mono fun x hc ↦ ⟨rfl,hc⟩),
    enclose j i j c b d l r h.2.1 rj ((cuts.and h.2.2).mono fun x hx ↦
      ⟨hx.2.2.1.2.1.symm,hx.1⟩)⟩

end GroupOptimization.GeneralDeltaIP.Oriented
