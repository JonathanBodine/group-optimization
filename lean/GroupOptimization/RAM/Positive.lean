import GroupOptimization.RAM.Output
import GroupOptimization.RAM.Silent

/-!
# Uniform LP computation on positive dimensions

The hypotheses here are supplied by the scalar RAM optimization theorem.
A certified machine determines a single solver, whose output is the state
after the fixed polynomial number of steps. This solver uses the input
arrays alone. The proof of successful execution uses the trace, as do
the bounds on scalar lengths.
-/

namespace GroupOptimization.GroupSFM.Machine

open OAI.Optimization.LinearProgramming RAMSim

/-- Exactly the domain of the source optimization theorem. -/
structure PositiveLP where
  m : ℕ
  d : ℕ
  rows : 0 < m
  cols : 0 < d
  A : Matrix (Fin m) (Fin d) ℚ
  b : Fin m → ℚ
  c : Fin d → ℚ

namespace PositiveLP

def dim (I : PositiveLP) := I.m + I.d

def input (I : PositiveLP) : Value :=
  .pair (.pair (.idx I.m) (.idx I.d)) (.pair (.mat I.A) (.pair (.rats I.b) (.rats I.c)))

def scalars (I : PositiveLP) : List ℚ := lpInput I.A I.b ++ List.ofFn I.c

def initial (I : PositiveLP) : Registers := RAM.start [I.m, I.d] I.scalars

def result (solve : LPSolver) (I : PositiveLP) : Value :=
  .lpResult I.m I.d (solve I.A I.b I.c)

theorem words : Time dim (fun I ↦ I.input.words) := by
  have hm : Time dim m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hd : Time dim d := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hw := ((hm.add (.const 1)).add (hd.add (.const 1))).add (.const 1)
  have hb := (hm.add hm).add (.const 1)
  have hc := (hd.add hd).add (.const 1)
  have ha := ((hm.mul hc).add hm).add (.const 1)
  simp only [input, Value.words, Value.mat_words, Value.rats_words]
  exact (hw.add ((ha.add ((hb.add hc).add (.const 1))).add (.const 1))).add (.const 1)

def env : Env PositiveLP :=
  ⟨fun _ ↦ silent, dim, input, fun I B ↦ I.input.width ≤ B, words,
    Small.budget fun _ _ h ↦ h⟩

end PositiveLP

/-- A witness for the source theorem, with its constants fixed. -/
structure OptimizationRAM where
  p : RAM.Program
  c : ℕ
  e : ℕ
  bC : ℕ
  bE : ℕ
  trace : ∀ I : PositiveLP, ∃ (k : ℕ) (r : Fin (k+1) → Registers),
    RAM.Trace p I.initial k r ∧ k ≤ RAM.polyBound c e I.dim ∧
    (∀ i, RAM.scalarBound (RAM.polyBound bC bE (RAM.totalBits I.scalars)) (r i)) ∧
    OptimizationOutput I.A I.b I.c (r (Fin.last k))

namespace OptimizationRAM

theorem exists_of (h : StronglyPolynomialOptimization) : Nonempty OptimizationRAM := by
  obtain ⟨p, c, e, bC, bE, ht⟩ := h
  exact ⟨p, c, e, bC, bE, fun I ↦ ht I.m I.d I.rows I.cols I.A I.b I.c⟩

variable (M : OptimizationRAM)

def solve : LPSolver := fun {m d} A b c ↦
  orbit M.p (RAM.start [m,d] (lpInput A b ++ List.ofFn c)) (RAM.polyBound M.c M.e (m+d))

theorem verified (I : PositiveLP) :
    OptimizationOutput I.A I.b I.c (M.solve I.A I.b I.c) ∧
    (∀ j, Ready M.p (orbit M.p I.initial j)) ∧
    ∀ j, RAM.scalarBound (RAM.polyBound M.bC M.bE (RAM.totalBits I.scalars))
      (orbit M.p I.initial j) := by
  obtain ⟨k, r, ht, hk, hb, ho⟩ := M.trace I
  have hh : (r (Fin.last k)).output ≠ none := by
    rcases ho with h | h | h <;> rw [h.1] <;> simp
  refine ⟨?_, ready ht hh, scalar ht hh hb⟩
  change OptimizationOutput I.A I.b I.c (orbit M.p I.initial (RAM.polyBound M.c M.e I.dim))
  rwa [padded ht hh hk]

theorem correct : LPCorrect M.solve := by
  intro m d hm hd A b c
  exact (M.verified ⟨m, d, hm, hd, A, b, c⟩).1

/-- The compiled subroutine never asks for an oracle response. -/
theorem standalone :
    SilentProgram PositiveLP.dim PositiveLP.input (PositiveLP.result M.solve) := by
  refine SilentProgram.of_run PositiveLP.words ?_
  have x : SP PositiveLP.env PositiveLP.input := Run.arg _
  have hm := x.fst.fst
  have hd := x.fst.snd
  have hs := hd.scalarInput x.snd.fst x.snd.snd.fst x.snd.snd.snd
  have ht := (hm.add hd).polyIndex M.c M.e
  have h := Run.simulate M.p M.bC M.bE hm hd ht hs
    (fun I ↦ (M.verified I).2.1) (fun I ↦ (M.verified I).2.2)
  exact h.payloads hm hd fun _ ↦ by unfold cells; omega

end OptimizationRAM

end GroupOptimization.GroupSFM.Machine
