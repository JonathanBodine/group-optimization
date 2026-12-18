import GroupOptimization.RAM.Dispatch
import GroupOptimization.RAM.Input

/-!
# Simulating a RAM run for a known polynomial horizon

The horizon is computed from the dimensions and fixed constants.
Every active iteration executes one instruction, and the remaining
iterations preserve the halted state. The input size of the RAM bit
bound is used only in the proof.
-/

namespace GroupOptimization.GroupSFM.Machine

open RAMSim OAI.Optimization.LinearProgramming

variable {Ω : Type*} {E : Env Ω} {m d T : Ω → ℕ} {xs : Ω → List ℚ}

namespace Run

theorem powIndex (h : SP E (fun u ↦ .idx (m u))) (e : ℕ) :
    SP E (fun u ↦ .idx (m u ^ e)) := by
  induction e with
  | zero => exact (one E).congr fun _ ↦ by rw [pow_zero]
  | succ e ih => exact (ih.mul h).congr fun _ ↦ by rw [pow_succ]

theorem polyIndex (h : SP E (fun u ↦ .idx (m u))) (c e : ℕ) :
    SP E (fun u ↦ .idx (RAM.polyBound c e (m u))) :=
  (const E c).mul ((h.add (one E)).powIndex e)

theorem ramCells (p : RAM.Program) (hm : SP E (fun u ↦ .idx (m u)))
    (hd : SP E (fun u ↦ .idx (d u))) (ht : SP E (fun u ↦ .idx (T u))) :
    SP E (fun u ↦ .idx (cells p (m u) (d u) (T u))) :=
  ((const E (limit p + 4)).add ((const E 2).mul (hm.add hd))).add ht

theorem inputBits (hx : SP E (fun u ↦ .list .rat (xs u)))
    (hw : Small E.N E.pre (fun u ↦ (Value.list .rat (xs u)).width))
    (c e : ℕ) :
    Small E.N E.pre (fun u ↦ RAM.polyBound c e (RAM.totalBits (xs u))) := by
  have h : Small E.N E.pre (fun u ↦ RAM.totalBits (xs u)) :=
    (hx.len.idx_time.of_time.mul (hw.add (.const 2))).mono fun u ↦ Value.totals _
  exact (Small.const c).mul ((h.add (.const 1)).pow e)

private theorem registerStorage (p : RAM.Program) {B : Ω → ℕ}
    (hu : Time E.N (fun u ↦ cells p (m u) (d u) (T u)))
    (hb : Small E.N E.pre B)
    (h : ∀ u i, RAM.scalarBound (B u) (orbit p (RAM.start [m u,d u] (xs u)) i)) :
    Storage E T (fun u i ↦ .registers (cells p (m u) (d u) (T u))
      (orbit p (RAM.start [m u,d u] (xs u)) i)) (fun _ _ _ ↦ True) := by
  constructor
  · refine ((((hu.mul hu).add ((Small.const 8).mul hu)).add
      (.const 8)).pull Sigma.fst).mono fun i ↦ ?_
    exact Value.registers_words (orbit_bound i.2.isLt.le)
  · exact ((hb.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦
      Value.registers_width _ (h i.1 i.2.val)

/-- The only inputs are the two dimensions, the scalar array and the
computed horizon. No trace data or bit bounds are supplied to the code. -/
theorem simulate (p : RAM.Program) (c e : ℕ)
    (hm : SP E (fun u ↦ .idx (m u))) (hd : SP E (fun u ↦ .idx (d u)))
    (ht : SP E (fun u ↦ .idx (T u))) (hx : SP E (fun u ↦ .list .rat (xs u)))
    (hr : ∀ u i, Ready p (orbit p (RAM.start [m u,d u] (xs u)) i))
    (hb : ∀ u i, RAM.scalarBound (RAM.polyBound c e (RAM.totalBits (xs u)))
      (orbit p (RAM.start [m u,d u] (xs u)) i)) :
    SP E (fun u ↦ .registers (cells p (m u) (d u) (T u))
      (orbit p (RAM.start [m u,d u] (xs u)) (T u))) := by
  refine hx.share fun D l h hw ↦ ?_
  have hu := ramCells p (hm.pull l) (hd.pull l) (ht.pull l)
  have store := registerStorage p (E := D) (T := T) (m := m) (d := d)
    hu.idx_time (h.inputBits hw c e) hb
  refine (ht.pull l).fold (hu.initialRAM (hm.pull l) (hd.pull l) h) store ?_
  intro F k _ hs
  exact advanceRAM p hs (fun i ↦ orbit_bound i.2.isLt.le)
    (fun _ ↦ by unfold cells; omega) (fun i ↦ hr i.1 i.2.val)

end Run

end GroupOptimization.GroupSFM.Machine
