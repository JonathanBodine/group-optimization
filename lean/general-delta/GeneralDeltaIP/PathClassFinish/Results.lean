import GeneralDeltaChallenges.PathClassCode
import GeneralDeltaIP.SignFinish.Results

/-! # Accounting for the two binary arrays in a path correction query -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

structure Query (t : ℕ) where
  r : ℕ
  n : ℕ
  s : ℕ
  F : Matrix (Fin r) (Fin n) (ZMod 2)
  R : Matrix (Fin s) (Fin n) (ZMod 2)
  bound : s ≤ t

variable {t k : ℕ}

def Query.dim (i : Query t) := i.r + i.n + i.s
def Query.src (i : Query t) := PathShift.input i.F i.R

theorem sourceTime :
    Time (@Query.dim t) (fun i ↦ TrimodularIP.Margin.size i.src) := by
  have nr : Time (@Query.dim t) Query.r := Small.base.mono fun i ↦ by unfold Query.dim; omega
  have nc : Time (@Query.dim t) Query.n := Small.base.mono fun i ↦ by unfold Query.dim; omega
  have ns : Time (@Query.dim t) Query.s := Small.base.mono fun i ↦ Nat.le_add_left ..
  have first := SignTable.sourceTime (A := Query.F) nr nc
  have rest := SignTable.sourceTime (A := Query.R) ns nc
  refine ((first.add rest).add (.const 1)).mono fun i ↦ (size_pair ..).trans ?_
  simp only [TrimodularIP.Margin.size,SignTable.source,Value.words,Value.width]
  omega

theorem finish (program : Procedure (@Query.src t)
    (fun i ↦ PathShift.reply i.F i.R k)) : PathShift.ShiftAt t k := by
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp program
  have words : Time (@Query.dim t) (fun u ↦ u.src.words) :=
    sourceTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make (@Query.dim t) Query.src words) y := code.rescale sourceTime
  obtain ⟨q,d,e,run⟩ := Act.finish active ok
  exact ⟨q,d,e,fun {_ _ _} F R bound ↦ run ⟨_,_,_,F,R,bound⟩⟩

end GroupOptimization.GeneralDeltaIP.PathClass
