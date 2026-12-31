import GeneralDeltaChallenges.OddProgram
import GeneralDeltaIP.ActualSeed.Results
import GeneralDeltaIP.CoreFind.Active
import GeneralDeltaIP.OddReduce.Results
import GeneralDeltaIP.Program.Basic

/-! # Compiling odd pivot selection on independent integer rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Matrix Cap GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program
open scoped Classical

private structure Task (D : ℕ) where
  r : ℕ
  n : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  full : LinearIndependent ℚ (overQ H).row
  cap : rho (Cap.rowSpace H) ≤ D

variable {D : ℕ}

private def Task.size (i : Task D) := i.r + i.n
private def Task.src (i : Task D) := input i.H
private def Task.accept (i : Task D) := correct i.H

private theorem Task.words :
    Time (@Task.size D) (fun i ↦ i.src.words) := by
  have r : Time (@Task.size D) Task.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have n : Time (@Task.size D) Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  simp only [Task.src, input, Value.integerMatrix, Value.words, Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ((n.add (.const 1)).add mat).add (.const 1)

private theorem empty_result {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (zero : r = 0) :
    correct H (.pair (.integerMatrix H) (.pair (.integerMatrix H) (.integerMatrix H))) := by
  subst r
  let I : Fin 0 → Fin n := Fin.elim0
  have v : valid H I := by simp [valid, det_fin_zero]
  have h : ready (chart H I) := fun i ↦ Fin.elim0 i
  obtain ⟨unit, binary, span, full, odd⟩ := reduce_ok H I v h
  refine ⟨I, ⟨v, odd, h, unit, binary, span, full⟩, ?_⟩
  apply congrArg₂ Value.pair
  · exact congrArg (Value.vec 0) (funext fun i ↦ Fin.elim0 i)
  apply congrArg₂ Value.pair
  · exact congrArg (Value.vec 0) (funext fun i ↦ Fin.elim0 i)
  exact congrArg (Value.vec 0) (funext fun i ↦ Fin.elim0 i)

theorem program_of (machine : Compute) : Program := by
  intro D
  let E := make (@Task.size D) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  let C := fun i : Task D ↦ i.r = 0
  have proc : Computes E Task.accept := by
    have mat := arg.snd
    refine branchAct (C := C) mat.len.empty ?_ ?_
    · exact ⟨_, actOn (mat.pair (mat.pair mat)) C, fun i ↦ empty_result i.val.H i.property⟩
    have src := actOn arg (fun i ↦ ¬ C i)
    have seed := Actual.eqSeed src.snd (fun i ↦ i.val.full)
      (fun i ↦ Nat.pos_of_ne_zero i.property)
    refine Gain.Reading.Core.chooseAct seed src fun F data ↦ ?_
    obtain ⟨I, out, cert⟩ := machine D data (fun i ↦ i.val.full) (fun i ↦ i.val.cap)
    exact ⟨_, out, fun i ↦ ⟨I i, cert i, rfl⟩⟩
  obtain ⟨_, data, ok⟩ := proc
  obtain ⟨q, d, e, run⟩ := Act.finish (N := @Task.size D) (src := Task.src)
    (h := Task.words) (accept := Task.accept) data ok
  exact ⟨q, d, e, fun {_ _} H full cap ↦ run ⟨_, _, H, full, cap⟩⟩

end GroupOptimization.GeneralDeltaIP.OddPivot
