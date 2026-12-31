import GeneralDeltaChallenges.ClauseCode
import GeneralDeltaIP.BidCode.Input
import GeneralDeltaIP.WalkCode.Rows
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding

/-! # Encoding rewards and labels on the expanded graph

True vertices receive the original weight plus the bonus for an
entire row. Every false copy receives one bonus and the group identity.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open GroupSFM GroupSFM.Machine

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

theorem pricesCode {w : ∀ i, Fin (n i) → ℤ}
    (weights : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (prices (w i))) := by
  have bonus : SP E (fun i ↦ .rat (extra (w i))) :=
    ((Bid.budgetCode (w := w) weights).addQ (Run.oneQ E)).congr fun _ ↦ by simp [extra]
  have count := WalkLP.statesCount weights.len
  have shift := count.castQ.mulQ bonus
  refine NumberLP.sumTable (fun i ↦ Numbering.fin (n i)) (fun i ↦ WalkLP.places (n i))
    (fun i u ↦ .rat (reward (w i) u)) ?_ ?_
  · refine weights.len.vec fun _ l j ↦ ?_
    exact (((weights.pull l).entry j).addQ (shift.pull l)).congr fun i ↦ by
      simp [reward, WalkLP.states, WalkLP.vertices, Numbering.node, Numbering.prod,
        Numbering.fin, Numbering.binary]
      rfl
  exact (WalkLP.placesCount weights.len).vec fun _ l _ ↦ bonus.pull l

theorem labelsCode {L : ∀ i, Labelling.{0} (n i)}
    (lab : SP E (fun i ↦ (L i).input)) :
    SP E (fun i ↦ (labels (L i)).input) := by
  have size : SP E (fun i ↦ .idx (n i)) := lab.snd.fst.len
  have tags : SP E (fun i ↦ .labels (L i).e (labels (L i)).γ) := by
    refine NumberLP.sumTable (fun i ↦ Numbering.fin (n i)) (fun i ↦ WalkLP.places (n i))
      (fun i u ↦ .groupIndex (L i).e (label (L i).γ u)) lab.snd.fst ?_
    exact (WalkLP.placesCount size).vec fun _ l _ ↦ lab.labellingGroup.fst.pull l
  exact lab.fst.both (tags.both lab.snd.snd)

end GroupOptimization.GeneralDeltaIP.Stable.Clause
