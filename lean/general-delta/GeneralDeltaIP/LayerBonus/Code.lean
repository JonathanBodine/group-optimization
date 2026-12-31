import GeneralDeltaChallenges.LayerBonus
import GeneralDeltaIP.TrioPath.Results
import GeneralDeltaIP.BoxClauseCode.Basic
import GroupOptimization.Tape.Tables
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Generating weights and forbidden literals from the path matrices -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Stable GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A : ∀ i, Placement (n i)}
  {j : Ω → Fin Cubic.h}

private theorem anyThree (R : Ω → Fin 3 → Prop) [∀ i, DecidablePred (R i)]
    (code : ∀ k, SP E (fun i ↦ .bit (decide (R i k)))) :
    SP E (fun i ↦ .bit (decide (∃ k, R i k))) := by
  exact ((code 0).disj ((code 1).disj (code 2))).iff fun i ↦ by simp [Fin.exists_fin_succ]

private theorem deadCode (path : SP E (fun i ↦ .integerMatrix (Terminals.pathMatrix (A i))))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (dead (A i) (j i)))) := by
  refine Run.finiteBranch (key := j)
    (body := fun u i ↦ .bit (decide (dead (A i) u)))
    (fun u ↦ idx.eqFin (j := fun _ ↦ u) (Run.const E u.val)) ?_
  intro u
  by_cases yes : Cubic.goal u = true
  · refine (anyThree (E := E) (fun i k ↦ Cubic.incl u k ∧ A i k = none) ?_).congr
      fun _ ↦ by simp [dead, yes]
    intro k
    by_cases used : Cubic.incl u k
    · have line : SP E (fun i ↦ .integerVector (Terminals.pathMatrix (A i) k)) :=
        path.get (i := fun _ ↦ k) (Run.const E k.val)
      refine (line.len.all (R := fun i v ↦ Terminals.pathMatrix (A i) k v = 0) ?_).iff
        fun _ ↦ by simp [used, Terminals.pathMatrix_none, funext_iff]
      intro F l v
      exact (((line.pull l).entry v).eqQ (Run.zeroQ F)).iff fun i ↦ by simp
    exact (Run.no E).congr fun _ ↦ by simp [used]
  exact (Run.no E).congr fun _ ↦ by simp [dead, yes]

private theorem conflictCode {x : ∀ i, Clause.Literal (Fin (n i))}
    (size : SP E (fun i ↦ .idx (n i)))
    (path : SP E (fun i ↦ .integerMatrix (Terminals.pathMatrix (A i))))
    (idx : SP E (fun i ↦ .idx (j i).val))
    (key : SP E (fun i ↦ (Numbering.fin (n i)).node.key (x i))) :
    SP E (fun i ↦ .bit (decide (conflict (A i) (j i) (x i)))) := by
  obtain ⟨v, b⟩ := WalkLP.nodeParts size key
  have bit := Box.RoundCode.flag b
  refine Run.finiteBranch (key := j)
    (body := fun u i ↦ .bit (decide (conflict (A i) u (x i))))
    (fun u ↦ idx.eqFin (j := fun _ ↦ u) (Run.const E u.val)) ?_
  intro u
  let sign := fun i ↦ if Cubic.goal u then !(x i).2 else (x i).2
  have value : SP E (fun i ↦ .rat (Box.act (sign i) 1 : ℤ)) := by
    cases goal : Cubic.goal u
    · exact (bit.ite (Run.oneQ E) (Run.oneQ E).negQ).congr fun i ↦ by
        cases hi : (x i).2 <;> simp [sign, goal, hi, Box.act]
    · exact (bit.ite (Run.oneQ E).negQ (Run.oneQ E)).congr fun i ↦ by
        cases hi : (x i).2 <;> simp [sign, goal, hi, Box.act]
  refine (anyThree (E := E) (fun i k ↦ Cubic.incl u k ∧ A i k = some ((x i).1, sign i))
    ?_).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro k
  by_cases used : Cubic.incl u k
  · have line : SP E (fun i ↦ .integerVector (Terminals.pathMatrix (A i) k)) :=
      path.get (i := fun _ ↦ k) (Run.const E k.val)
    exact ((line.entry v).eqQ value).iff fun _ ↦ by simp [used, Terminals.pathMatrix_some]
  exact (Run.no E).congr fun _ ↦ by simp [used]

theorem layerBonusCode : LayerBonusCode := by
  intro Ω E n s A w size count paths data
  have dim := count.mul (Run.const E Cubic.h)
  refine size.both (Q := fun _ _ ↦ True) ?_
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine dim.vector fun F l p ↦ ?_
    have row := (count.pull l).gridRow (Run.const F Cubic.h) p
    have idx := (Run.const F Cubic.h).unpackVertex (count.pull l) p
    have path := (paths.pull l).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1) row
    have old := (data.pull l).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1) row
    have test := deadCode (j := fun i ↦ (finProdFinEquiv.symm i.2).2) path idx
    have price := old.entry (j := fun i ↦ (finProdFinEquiv.symm i.2).2) idx
    exact (test.ite (Run.zeroQ F) price).congr fun i ↦ by simp [layerScheme, apply_ite Value.rat]
  refine dim.vec fun F l p ↦ ((WalkLP.statesCount size).pull l).vec fun G r u ↦ ?_
  have row := (count.pull l).gridRow (Run.const F Cubic.h) p
  have idx := (Run.const F Cubic.h).unpackVertex (count.pull l) p
  have path := (paths.pull l).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1) row
  have key := WalkLP.atKey (E := G) (fun i ↦ (Numbering.fin (n i.1.1)).node) u
  exact conflictCode (j := fun i ↦ (finProdFinEquiv.symm i.1.2).2)
    (size.pull (r.trans l)) (path.pull r) (idx.pull r) key

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
