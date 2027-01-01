import GeneralDeltaIP.Paper2.FlagAlgorithm

/-! # A uniform program for Lemma 2.5, with no corank parameter -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

open GroupSFM GroupSFM.Machine GroupConstrainedIP.Certificates TrimodularIP.Program

structure Task (D : ℕ) where
  h : ℕ
  k : ℕ
  n : ℕ
  H : Matrix (Fin h) (Fin n) ℤ
  K : Matrix (Fin k) (Fin n) ℤ
  a : LinearIndependent ℚ (overQ H).row
  b : LinearIndependent ℚ (overQ K).row
  sub : Cap.rowSpace H ≤ Cap.rowSpace K
  left : rho (Cap.rowSpace H) ≤ D
  right : rho (Cap.rowSpace K) ≤ D

def Task.size (i : Task D) := i.h + i.k + i.n
def Task.src (i : Task D) := input i.H i.K
def Task.accept (i : Task D) := correct i.H i.K

theorem Task.words : Time (@Task.size D) (fun i ↦ i.src.words) := by
  have a : Time (@Task.size D) Task.h := Small.base.mono fun i ↦ by unfold Task.size; omega
  have b : Time (@Task.size D) Task.k := Small.base.mono fun i ↦ by unfold Task.size; omega
  have c : Time (@Task.size D) Task.n := Small.base.mono fun i ↦ by unfold Task.size; omega
  have row := (c.add c).add (.const 1)
  have m := ((a.mul row).add a).add (.const 1)
  have n := ((b.mul row).add b).add (.const 1)
  simp only [Task.src,input,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ((Small.const 4).add (((c.add (.const 1)).add ((m.add n).add (.const 1))).add
    (.const 1))).add (.const 1)

theorem program : Program := by
  intro D
  let E := make (@Task.size D) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  have proc : Computes E Task.accept := by
    refine Gain.Reading.Core.chooseAct arg.fst arg fun F data ↦ ?_
    have a (i : Task D) : Presents i.H (Cap.rowSpace i.H) := ⟨i.a,rfl⟩
    have b (i : Task D) : Presents i.K (Cap.rowSpace i.K) := ⟨i.b,rfl⟩
    let R := fun i : Task D ↦ i.k - i.h
    have cols : SP F (fun i ↦ .idx i.n) := data.snd.fst
    have x : SP F (fun i ↦ .integerMatrix i.H) := data.snd.snd.fst
    have y : SP F (fun i ↦ .integerMatrix i.K) := data.snd.snd.snd
    obtain ⟨T,t,ht⟩ := basis_code a Task.left cols x
    obtain ⟨U,u,hu⟩ := extend_code (r := R) a b Task.sub Task.left Task.right cols x y
      (fun i ↦ rfl)
    obtain ⟨W,w,hw⟩ := equation_code (r := R) a b Task.sub Task.left Task.right cols x y
      (fun i ↦ rfl)
    exact ⟨_,t.both (u.both w),fun i ↦
      ⟨T i,U i,W i,rfl,(ht i).1,(ht i).2,hu i,hw i⟩⟩
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.size D) (src := Task.src)
    (h := Task.words) (accept := Task.accept) data ok
  exact ⟨q,d,e,fun {_ _ _} H K a b s x y ↦ run ⟨_,_,_,H,K,a,b,s,x,y⟩⟩

theorem shortFlagBases : ShortFlagBases := ⟨extension,surjection,program⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
