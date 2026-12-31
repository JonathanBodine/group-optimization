import GeneralDeltaChallenges.RegularCutCode
import GeneralDeltaIP.BinaryAdvance.Basic
import GeneralDeltaIP.ReachCode.VisitCode
import GroupOptimization.Tape.Tables

/-! # Computing a fixed-rank prediction and its closed shore -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset GroupSFM GroupSFM.Machine BinaryCode Stable
open scoped Classical

private theorem fixedMatrix {m : ℕ} {Ω : Type} (E : Env Ω) (F : Mat m) :
    SP E (fun _ ↦ matrix F) := by
  refine Run.fixedVector fun j ↦ Run.fixedVector fun k ↦ ?_
  cases decide (F j k ≠ 0)
  · exact Run.no E
  · exact Run.yes E

theorem predictCode : PredictCode := by
  intro m Ω E n B a c F mat left right index
  have inner : SP E (fun i ↦ matrix (F i)) := by
    refine Run.finiteBranch (key := F) (body := fun M _ ↦ matrix M) ?_ (fixedMatrix E)
    intro M
    refine (index.eq (Run.const E ((Fintype.equivFin (Mat m)) M).val)).iff fun i ↦ ?_
    exact ⟨fun h ↦ (Fintype.equivFin (Mat m)).injective (Fin.ext h),
      fun h ↦ by rw [h]⟩
  have rows : SP E (fun i ↦ matrix ((B i).submatrix (a i) id)) :=
    Run.fixedVector fun j ↦ mat.get (i := fun i ↦ a i j) (left j)
  have cols : SP E (fun i ↦ matrix ((B i).submatrix id (c i))) := by
    refine mat.len.vec fun _ l j ↦ ?_
    have row := (mat.pull l).get (i := fun i ↦ i.2) j
    exact Run.fixedVector fun t ↦ row.get (i := fun i ↦ c i.1 t) ((right t).pull l)
  exact product (product cols inner (Run.const E m)) rows mat.len

theorem floodCode : FloodCode := by
  intro Ω E n B C X mat pred mask
  have edges : SP E (fun i ↦ (Numbering.fin (n i)).edges (faults (B i) (C i))) := by
    unfold Numbering.edges Numbering.table Numbering.fin
    refine mat.len.vec fun _ l j ↦ ?_
    have d := difference ((mat.pull l).get (i := fun i ↦ i.2) j)
      ((pred.pull l).get (i := fun i ↦ i.2) j)
    refine (mat.len.pull l).vec fun _ q k ↦ ?_
    refine ((d.pull q).get (i := fun i ↦ i.2) k).congr fun _ ↦ ?_
    exact congrArg Value.bit (decide_eq_decide.mpr (by simp [faults,sub_eq_zero]))
  refine mat.len.mask fun _ l j ↦ ?_
  refine ((mat.len.pull l).any (R := fun (i : Steps n) u ↦
    u ∈ X i.1 ∧ CanReach (faults (B i.1) (C i.1)) u i.2) ?_).iff fun _ ↦ by simp [flood]
  intro F q u
  have reach := Numbering.canReachCode (E := F)
    (L := fun i ↦ Numbering.fin (n i.1.1))
    (D := fun i ↦ faults (B i.1.1) (C i.1.1))
    (s := fun i ↦ i.2) (t := fun i ↦ i.1.2)
    (edges.pull (q.trans l)) u (j.pull q)
  exact ((mask.pull (q.trans l)).mem u).conj reach

end GroupOptimization.GeneralDeltaIP.RecoverRegular
