import GeneralDeltaChallenges.PortEncode
import GroupOptimization.Minimization.BatchProgram
import GroupOptimization.Minimization.Vectors
import GroupOptimization.Tape.Tables
import TrimodularIP.SearchCode.BoxCode

namespace GroupOptimization.GeneralDeltaIP.PortChart

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode Matrix
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

private theorem append3 {x : ∀ i, Fin (n i) → Bin} (y : Fin 3 → Bin)
    (h : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (Fin.append (x i) y)) := by
  have con : SP E (fun _ ↦ vector y) := by
    refine Run.fixedVector fun j ↦ ?_
    cases decide (y j ≠ 0)
    · exact Run.no E
    · exact Run.yes E
  exact Run.concat (U := fun _ ↦ Bin) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := x) (y := fun _ ↦ y) h con

private theorem cols {n r : ℕ} (A : Table (Fin n) r Bin) (i : Fin (r+2)) :
    orderCols A i = Fin.append (A.mat i) (fun j ↦ A.extended i (.inr j)) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    change A.extended i (finSumFinEquiv.symm (finSumFinEquiv (.inl j))) = _
    rw [Equiv.symm_apply_apply, Fin.append_left]
    rfl
  | right j =>
    change A.extended i (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = _
    rw [Equiv.symm_apply_apply, Fin.append_right]

theorem orderCode : OrderCode := by
  intro Ω E n r A _ data
  have a := append3 ![1,0,1] data.snd.fst
  have b := append3 ![0,1,1] data.snd.snd
  have rest : SP E (fun i ↦ Value.vec (r i) fun j ↦
      vector (Fin.append ((A i).T j) (0 : Fin 3 → Bin))) := by
    refine data.fst.len.vec fun _ l j ↦ ?_
    exact append3 0 ((data.fst.pull l).get (i := fun i ↦ i.2) j)
  refine ((rest.prepend b).prepend a).congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  rw [cols]
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

private theorem scaled {x : ∀ i, Fin (n i + 3) → ℤ} (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (fun j : Fin (n i) ↦
      x i (Fin.natAdd (n i) (2 : Fin 3)) * x i (Fin.castAdd 3 j))) := by
  have factor := data.entry (j := fun i ↦ Fin.natAdd (n i) (2 : Fin 3)) (size.add (Run.const E 2))
  refine size.vector fun _ l j ↦ ?_
  have val := (data.pull l).entry (j := fun i ↦ i.2.castAdd 3) j
  exact ((factor.pull l).mulQ val).congr fun _ ↦ by simp

theorem normalizeCode : NormalizeCode := by
  intro Ω E n r T size data
  have rows : SP E (fun i ↦ .idx (r i)) := (data.len.sub (Run.const E 2)).congr fun i ↦ by simp
  have first := data.get (i := fun _ ↦ 0) (Run.zero E)
  have second := data.get (i := fun _ ↦ 1) (Run.one E)
  refine Run.both (P := fun _ _ ↦ True) ?_ ((scaled size first).both (scaled size second))
  refine rows.vec fun D l j ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2.succ.succ) (j.add (Run.const D 2))
  refine (size.pull l).vector fun _ t k ↦ ?_
  exact (row.pull t).entry (j := fun i ↦ i.2.castAdd 3) k

end GroupOptimization.GeneralDeltaIP.PortChart
