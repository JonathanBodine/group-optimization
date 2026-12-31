import GeneralDeltaChallenges.PathBlocks
import GeneralDeltaIP.ReachCode.VisitCode

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset GroupSFM GroupSFM.Machine Stable
open scoped Classical

theorem blockCode : BlockCode := by
  intro Ω E r n k p D P data
  have mat := data.fst.snd.snd
  have inner := data.snd.fst.fst
  have edges : SP E (fun i ↦ (Numbering.fin (r i)).edges (adjacency (D i) (P i))) := by
    unfold Numbering.edges Numbering.table Numbering.fin
    refine mat.len.vec fun _ l u ↦ ?_
    have first := (mat.pull l).get (i := fun i ↦ i.2) u
    refine (mat.len.pull l).vec fun _ m v ↦ ?_
    have last := (mat.pull (m.trans l)).get (i := fun i ↦ i.2) v
    have mask := inner.pull (m.trans l)
    refine (mask.len.any (R := fun (i : Steps (fun u : Steps r ↦ r u.1)) j ↦ j ∈ (P i.1.1).inner ∧
      D i.1.1 i.1.2 j ≠ 0 ∧ D i.1.1 i.2 j ≠ 0) ?_).congr fun i ↦ ?_
    · intro _ t j
      have a := (first.pull (t.trans m)).get (i := fun i ↦ i.2) j
      have b := (last.pull t).get (i := fun i ↦ i.2) j
      exact ((mask.pull t).mem j).conj (a.conj b)
    · exact congrArg Value.bit (decide_eq_decide.mpr (by simp [adjacency]))
  refine mat.len.vec fun _ l u ↦ ?_
  refine (mat.len.pull l).mask fun F m v ↦ ?_
  have reach := Numbering.canReachCode (E := F)
    (L := fun i ↦ Numbering.fin (r i.1.1))
    (D := fun i ↦ adjacency (D i.1.1) (P i.1.1))
    (s := fun i ↦ i.1.2) (t := fun i ↦ i.2)
    (edges.pull (m.trans l)) (u.pull m) v
  exact reach.iff fun _ ↦ by simp [block]

end GroupOptimization.GeneralDeltaIP.PathPlacement
