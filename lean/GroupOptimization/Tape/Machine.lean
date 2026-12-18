import GroupOptimization.Tape.Step

/-!
# Bounded execution of a binary machine

The clock is computed by the caller. The simulation always returns
the output at the end of that many transitions. A verified earlier halt
suffices for the exact return value. The simulation has a polynomial
charge even on inputs for which a machine never halts.
-/

namespace GroupOptimization.GroupSFM.Machine

open Turing

namespace Tape

variable {k q : ℕ} (M : MultiTapeTM k Bool (Fin q)) (x : List Bool)

noncomputable def run (n : ℕ) := M.runFrom (M.initCfg x) n

theorem run_succ (n : ℕ) : run M x (n+1) = M.step (run M x n) :=
  Function.iterate_succ_apply' _ _ _

theorem length_output (n : ℕ) : (run M x n).output.length ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run_succ]
    exact (output_le _ _).trans (Nat.succ_le_succ ih)

end Tape

open Tape

namespace Run

variable {Ω : Type*} {E : Env Ω} {k q : ℕ} {n : Ω → ℕ} {x y : Ω → List Bool}

private theorem tapeStorage (M : MultiTapeTM k Bool (Fin q))
    (hx : SP E (fun u ↦ .list .bit (x u))) (hn : SP E (fun u ↦ .idx (n u))) :
    Storage E n (fun u i ↦ view (n u-i) (run M (x u) i)) (fun _ _ _ ↦ True) := by
  constructor
  · have t := hn.idx_time
    have h : Time E.N (fun u ↦ q + (x u).length + k * (4*(2*n u+1)+1) + k + 2*n u + 10) :=
      (((((Small.const q).add hx.len.idx_time).add
        ((Small.const k).mul (((Small.const 4).mul
          (((Small.const 2).mul t).add (.const 1))).add (.const 1)))).add
          (.const k)).add ((Small.const 2).mul t)).add (.const 10)
    refine (h.pull Sigma.fst).mono fun i ↦ (view_words _ _).trans ?_
    have ht := (length_output M (x i.1) i.2.val).trans i.2.isLt.le
    gcongr
    exact Nat.sub_le _ _
  · simp only [view_width]
    exact .const 0

theorem tapeRun (M : MultiTapeTM k Bool (Fin q))
    (hx : SP E (fun u ↦ .list .bit (x u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list .bit (run M (x u) (n u)).output) := by
  have h := hn.fold (tapeStart (x := x) M hn) (tapeStorage M hx hn)
  suffices hs : SP E (fun u ↦ view (n u - n u) (run M (x u) (n u))) from hs.snd.snd
  refine h fun D l hi hc ↦ ?_
  let r := fun i : Steps n ↦ n i.1 - (i.2.val + 1)
  have hr := (hn.pull l).sub (hi.add (one D))
  have step : SP D (fun i ↦ view (r i + 1) (run M (x i.1) i.2.val)) :=
    hc.congr fun i ↦ by
      have := i.2.isLt
      rw [show n i.1 - i.2.val = r i + 1 by unfold r; omega]
  exact (tapeStep M (hx.pull l) hr step).congr fun _ ↦ by rw [run_succ]

/-- Exact observation at the timeout. No promise on inputs. -/
theorem bitMachine (B : TreePaths.BitMachine)
    (hx : SP E (fun u ↦ .list .bit (x u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list .bit (run B.tm (x u) (n u)).output) :=
  tapeRun B.tm hx hn

/-- Exact output when the original machine returns within the allowance. -/
theorem bitMachineReturns (B : TreePaths.BitMachine)
    (hx : SP E (fun u ↦ .list .bit (x u))) (hn : SP E (fun u ↦ .idx (n u)))
    (ho : ∀ u, B.returns (x u) (y u) (n u)) : SP E (fun u ↦ .list .bit (y u)) := by
  refine (bitMachine B hx hn).congr fun u ↦ ?_
  obtain ⟨t, ht, hh, hy⟩ := ho u
  rw [Tape.run, MultiTapeTM.runFrom_eq_of_halt _ _ ht hh, hy]

end Run
end GroupOptimization.GroupSFM.Machine
