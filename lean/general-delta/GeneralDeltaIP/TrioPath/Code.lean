import GeneralDeltaIP.TrioPath.Placed
import GeneralDeltaIP.TerminalLists.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

open GroupSFM GroupSFM.Machine

namespace PathProof

variable {Ω : Type} {E : Env Ω} {s : Ω → ℕ} {M : ∀ i, Trio (s i)} {v : ∀ i, Fin (s i)}

private theorem test (data : SP E (fun i ↦ .integerMatrix (M i)))
    (key : SP E (fun i ↦ .idx (v i).val)) (j : Fin 3) :
    SP E (fun i ↦ .bit (decide (M i j (v i) ≠ 0))) := by
  have mat : SP E (fun i ↦ .mat (overQ (M i))) := data
  exact (((mat.line (i := fun _ ↦ j) (Run.const E j.val)).entry key).eqQ
    (Run.zeroQ E)).neg.iff fun i ↦ by simp [overQ]

private theorem candCode (data : SP E (fun i ↦ .integerMatrix (M i)))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (candidate (M i) (v i)))) := by
  have x := test data key 0
  have y := test data key 1
  have size : SP E (fun i ↦ .idx (s i)) := (data.get (i := fun _ ↦ 0) (Run.zero E)).len
  refine ((x.disj y).conj (size.all (R := fun i w ↦
    (M i 0 w ≠ 0 → M i 0 (v i) ≠ 0) ∧ (M i 1 w ≠ 0 → M i 1 (v i) ≠ 0)) ?_)).iff fun _ ↦ Iff.rfl
  intro _ l k
  have z := test (M := fun i : Steps s ↦ M i.1) (v := fun i ↦ i.2) (data.pull l) k
  exact ((z 0).imp (x.pull l)).conj ((z 1).imp (y.pull l))

private theorem chosenCode (data : SP E (fun i ↦ .integerMatrix (M i)))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (chosen (M i) (v i)))) := by
  have size : SP E (fun i ↦ .idx (s i)) := (data.get (i := fun _ ↦ 0) (Run.zero E)).len
  refine ((candCode data key).conj (size.all (R := fun i w ↦ candidate (M i) w → v i ≤ w) ?_)).iff fun _ ↦ Iff.rfl
  intro _ l k
  exact ((candCode (M := fun i : Steps s ↦ M i.1) (v := fun i ↦ i.2)
    (data.pull l) k).imp ((key.pull l).le k)).iff fun _ ↦ Iff.rfl

private theorem middleCode (data : SP E (fun i ↦ .integerMatrix (M i))) :
    SP E (fun i ↦ .integerVector (middle (M i))) := by
  have x : SP E (fun i ↦ .integerVector (M i 0)) := data.get (i := fun _ ↦ 0) (Run.zero E)
  have y : SP E (fun i ↦ .integerVector (M i 1)) := data.get (i := fun _ ↦ 1) (Run.one E)
  refine x.len.vector fun F l k ↦ ?_
  have z := chosenCode (M := fun i : Steps s ↦ M i.1) (v := fun i ↦ i.2) (data.pull l) k
  have a := (x.pull l).entry k
  have b := (y.pull l).entry k
  refine (z.ite ((a.eqQ (Run.zeroQ F)).ite b a.negQ) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : chosen (M i.1) i.2 <;> by_cases zero : M i.1 0 i.2 = 0 <;>
    simp [middle,h,zero]

theorem posCode (data : SP E (fun i ↦ .integerMatrix (M i))) :
    SP E (fun i ↦ .integerMatrix (positions (M i))) := by
  have x : SP E (fun i ↦ .integerVector (M i 0)) := data.get (i := fun _ ↦ 0) (Run.zero E)
  have y : SP E (fun i ↦ .integerVector (M i 1)) := data.get (i := fun _ ↦ 1) (Run.one E)
  have z := middleCode data
  have left : SP E (fun i ↦ .integerVector (M i 0 + middle (M i))) := by
    refine x.len.vector fun F l k ↦ ?_
    exact (((x.pull l).entry k).addQ ((z.pull l).entry k)).congr fun i ↦ by simp
  have right : SP E (fun i ↦ .integerVector (middle (M i) - M i 1)) := by
    refine y.len.vector fun F l k ↦ ?_
    exact (((z.pull l).entry k).subQ ((y.pull l).entry k)).congr fun i ↦ by simp
  refine (Run.const E 3).vec fun F l j ↦ ?_
  have a := j.eqFin (j := fun _ ↦ 0) (Run.zero F)
  have b := j.eqFin (j := fun _ ↦ 1) (Run.one F)
  refine (a.ite (left.pull l) (b.ite (z.pull l) (right.pull l))).congr ?_
  rintro ⟨i,u⟩
  fin_cases u <;> simp [positions] <;> rfl

end PathProof

theorem pathCode : PathCode := by
  intro Ω E t B data legal
  choose p valid eq using fun i ↦ PathProof.place (legal i)
  exact ⟨p,(PathProof.posCode data).congr fun i ↦ congrArg Value.integerMatrix (eq i).symm,valid⟩

end GroupOptimization.GeneralDeltaIP.Terminals
