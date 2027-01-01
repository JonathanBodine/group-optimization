import GeneralDeltaIP.Paper2.LPCode

/-! # The two uniform rational LP solvers in Theorem 2.7 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

open Certificates

structure Task where
  m : ℕ
  n : ℕ
  A : Mat ℤ m n
  b : Fractions m
  c : Fractions n

namespace Task
def size (i : Task) := i.m + i.n
def src (i : Task) := input i.A i.b i.c

theorem words : Time size (fun i ↦ i.src.words) := by
  have a : Time size m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have r : Time size n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have v := (a.add a).add (.const 1)
  have w := (r.add r).add (.const 1)
  have mat := ((a.mul w).add a).add (.const 1)
  have pair := fun {x y : Task → ℕ} (u : Time size x) (t : Time size y) ↦
    (u.add t).add (.const 1)
  simp only [src,input,Value.fractions,Value.integerVector,Value.integerMatrix,Value.words,
    Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact pair mat (pair (pair v v) (pair w w))

end Task

def Task.env : Env Task := make Task.size Task.src Task.words

theorem inequality :
    ∃ y, SP Task.env y ∧ ∀ i, LPReply i.A i.b.val i.c.val (y i) := by
  obtain ⟨solver,ok,prog⟩ := lpProgram.{0}
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  have arg : SP Task.env Task.src := Run.arg _
  have u := resultProgram prog (A := Task.A) (w := Task.b) (v := Task.c)
    arg.fst arg.snd.fst arg.snd.snd
  exact ⟨_,u,fun i ↦ correct ok i.A i.b i.c⟩

theorem equality :
    ∃ y, SP Task.env y ∧ ∀ i, Standard i.A i.b.val i.c.val (y i) := by
  obtain ⟨solver,ok,prog⟩ := lpProgram.{0}
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact standard_code (A := Task.A) (b := Task.b) (c := Task.c) ok prog (Run.arg _)

theorem certifyingLP : CertifyingLP := by
  obtain ⟨x,u,t⟩ := inequality
  obtain ⟨y,v,w⟩ := equality
  obtain ⟨p,d,e,h⟩ := Prices.compile (s := Task.size) (x := Task.src) (h := Task.words) u
    (P := fun i ↦ LPReply i.A i.b.val i.c.val) t
  obtain ⟨q,f,g,k⟩ := Prices.compile (s := Task.size) (x := Task.src) (h := Task.words) v
    (P := fun i ↦ Standard i.A i.b.val i.c.val) w
  exact ⟨p,q,d,e,f,g,fun {_ _} A b c ↦
    ⟨full,h ⟨_,_,A,b,c⟩,k ⟨_,_,A,b,c⟩⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

theorem roundingAndLP : RoundingAndLP := ⟨Prices.shortPrices,Certifying.certifyingLP⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2
