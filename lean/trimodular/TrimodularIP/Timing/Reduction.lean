import TrimodularIP.Timing.Empty

/-!
# The timed reduction in Proposition 2.3

The two subroutine hypotheses are explicit. The unit-box call is made in
`Translation.invoke`, reached once through the active branch of the
working-vertex computation. No unit-box call occurs in the zero-variable
or infeasible LP branch.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open IP GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM.Machine
open Program Short Short.Translation
open scoped Classical

theorem reduceFullColumn (compress : TimedCompression) (solve : UnitBox.BinarySolver) :
    FullColumnMin := by
  let S := {I : TrimodularIP.Instance // RankMinors I.A 3 ∧ (overQ I.A).rank = I.n}
  let N := fun i : S ↦ i.val.m + i.val.n
  let src := fun i : S ↦ i.val.input
  have h : Time N (fun i ↦ (src i).words) := inputWords.pull (fun i : S ↦ i.val)
  let E := make N src h
  have a : Act E src := Act.arg _ rfl
  let C := fun i : S ↦ i.val.n = 0
  have prog : Computes E (fun i ↦ acceptable i.val) := by
    refine branchAct (C := C) a.snd.snd.fst.len.empty ?_ ?_
    · exact emptyAct (I := fun i : {i // C i} ↦ i.val.val) (actOn a C) (fun i ↦ i.2)
    exact positiveAct (I := fun i : {i // ¬ C i} ↦ i.val.val) solve compress
      (actOn a (fun i ↦ ¬ C i)) (fun i ↦ Nat.pos_of_ne_zero i.2)
      (fun i ↦ i.val.2.2) (fun i ↦ i.val.2.1)
  obtain ⟨out,hout,ok⟩ := prog
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ acceptable i.val) hout ok
  exact ⟨q,d,e,fun I hm hr ↦ r ⟨I,hm,hr⟩⟩

/-- The timed reduction to the two outstanding algorithmic results. -/
theorem trimodular_of_compression_and_box (compress : TimedCompression)
    (solve : UnitBox.BinarySolver) : Trimodular :=
  trimodular_of_fullColumnMin (reduceFullColumn compress solve)

end GroupOptimization.TrimodularIP
