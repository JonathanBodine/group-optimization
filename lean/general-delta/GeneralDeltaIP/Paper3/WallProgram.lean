import GeneralDeltaChallenges.Paper3WallProgram
import GeneralDeltaIP.Paper3.WallProgramCode
import GeneralDeltaIP.Paper2.FlagAlgorithm

/-! # One uniform program for testing and orienting a proposed subwall -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open GroupConstrainedIP.Certificates TrimodularIP.Program

structure Task where
  r : ℕ
  h : ℕ
  n : ℕ
  A : Matrix (Fin r) (Fin n) ℤ
  H : Matrix (Fin h) (Fin n) ℤ

def Task.size (i : Task) := i.r + i.h + i.n
def Task.src (i : Task) := S2.ShortFlag.input i.A i.H
def Task.post (i : Task) := result i.A i.H

theorem Task.words : Time Task.size (fun i ↦ i.src.words) := by
  have a : Time Task.size Task.r := Small.base.mono fun i ↦ by unfold Task.size; omega
  have b : Time Task.size Task.h := Small.base.mono fun i ↦ by unfold Task.size; omega
  have c : Time Task.size Task.n := Small.base.mono fun i ↦ by unfold Task.size; omega
  have row := (c.add c).add (.const 1)
  have u := ((a.mul row).add a).add (.const 1)
  have v := ((b.mul row).add b).add (.const 1)
  simp only [Task.src,S2.ShortFlag.input,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ((Small.const 4).add (((c.add (.const 1)).add ((u.add v).add (.const 1))).add
    (.const 1))).add (.const 1)

theorem compute {Ω : Type} {E : Env Ω} {r h n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {H : ∀ i, Matrix (Fin (h i)) (Fin (n i)) ℤ}
    (cols : SP E fun i ↦ .idx (n i))
    (a : SP E fun i ↦ .integerMatrix (A i)) (g : SP E fun i ↦ .integerMatrix (H i)) :
    ∃ out, SP E out ∧ ∀ i, result (A i) (H i) (out i) := by
  obtain ⟨_,_,u,p⟩ := S2.ShortFlag.independent_rows g
  obtain ⟨_,B,v,q⟩ := S2.ShortFlag.dual_rows cols u p
  have eq (i) : null (overQ (B i)) = Cap.rowSpace (H i) := by
    rw [← Binary.dual_dual (Cap.rowSpace (H i)),← (q i).2,Cap.dual_rowSpace]
    rfl
  have x : SP E (fun i ↦ .mat (overQ (A i))) := a
  have y : SP E (fun i ↦ .mat (overQ (B i))) := v
  have z : SP E (fun i ↦ .mat (overQ (H i))) := g
  let P := fun i ↦ rows (overQ (A i))
  let Q := fun i ↦ null (overQ (B i))
  let S := fun i ↦ sweep (P i) (Q i) (n i)
  have m := sweepCode x y cols
  have rank : SP E (fun i ↦ .bit (decide (Module.finrank ℚ (P i) = Module.finrank ℚ (Q i)))) := by
    refine (x.matrixRank.eq z.matrixRank).iff fun i ↦ ?_
    rw [show Q i = _ from eq i,rank_eq_finrank_span_row,rank_eq_finrank_span_row]
    rfl
  have ok : SP E (fun i ↦ .bit (decide (Q i = (P i).map (RationalWall.turn (sign (S i)))))) :=
    (rank.conj (testCode x y m cols)).iff fun i ↦ accept _ _ _
  refine ⟨_,ok.both m,fun i ↦ ⟨_,sign (S i),rfl,?_,?_⟩⟩
  · rw [decide_eq_true_eq,← eq i]
    exact ⟨fun e ↦ ⟨_,e⟩,complete (P i) (Q i)⟩
  rw [decide_eq_true_eq,← eq i]
  exact id

theorem orientationMachine : OrientationMachine := by
  let E := make Task.size Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  have proc : Computes E Task.post := by
    refine Gain.Reading.Core.chooseAct arg.fst arg fun F data ↦ ?_
    exact compute (A := Task.A) (H := Task.H) data.snd.fst data.snd.snd.fst data.snd.snd.snd
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := Task.size) (src := Task.src)
    (h := Task.words) (accept := Task.post) data ok
  exact ⟨q,d,e,fun {_ _ _} A H ↦ run ⟨_,_,_,A,H⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
