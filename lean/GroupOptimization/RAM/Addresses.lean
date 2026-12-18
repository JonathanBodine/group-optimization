import GroupOptimization.RAM.Trace

/-!
# Polynomial space for every address register and control word

Address values can grow by at most one per instruction, once the
constants of the fixed program are accounted for. We only need finite
prefixes of the banks, even when the input list extends beyond them.
This bound also covers the program counter and the output tag.
-/

namespace GroupOptimization.GroupSFM.RAMSim

open OAI.Optimization.LinearProgramming.RAM

/-- Ceiling for all natural numbers occurring in the instruction itself. -/
def ceiling : Instr → ℕ
  | .const d _ | .jump d | .halt d => d
  | .copy d a | .load d a | .store d a | .addrConst d a | .addrCopy d a
  | .incr d a | .decr d a | .addrLoad d a | .addrStore d a => max d a
  | .add d a b | .sub d a b | .mul d a b | .div d a b => max d (max a b)
  | .branchLT a b t f | .branchAddrLT a b t f => max (max a b) (max t f)

def limit : Program → ℕ
  | [] => 0
  | i :: p => max (ceiling i) (limit p)

theorem ceiling_le {p : Program} {i : Instr} (hi : i ∈ p) : ceiling i ≤ limit p := by
  induction p with
  | nil => cases hi
  | cons j p ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

/-- An exclusive ceiling. The unused output slot is encoded by 3. -/
structure Bounded (U : ℕ) (s : Registers) : Prop where
  pc : s.pc < U
  tag : s.output.getD 3 < U
  index : ∀ j, s.index j < U

namespace Bounded

variable {U : ℕ} {s t : Registers} {i : Instr} {p : Program}

theorem mono {W : ℕ} (h : Bounded U s) (hUW : U ≤ W) : Bounded W s :=
  ⟨h.pc.trans_le hUW, h.tag.trans_le hUW, fun j ↦ (h.index j).trans_le hUW⟩

theorem write (h : Bounded U s) (j : ℕ) (a : ℚ) : Bounded (U+1) (s.putData j a) :=
  ⟨Nat.succ_lt_succ h.pc, Nat.lt_succ_of_lt h.tag, fun i ↦ Nat.lt_succ_of_lt (h.index i)⟩

theorem address (h : Bounded U s) (j : ℕ) {a : ℕ} (ha : a < U+1) :
    Bounded (U+1) (s.putIndex j a) := by
  refine ⟨Nat.succ_lt_succ h.pc, Nat.lt_succ_of_lt h.tag, fun i ↦ ?_⟩
  change Function.update s.index j a i < U+1
  by_cases he : i = j
  · rwa [he, Function.update_self]
  rw [Function.update_of_ne he]
  exact Nat.lt_succ_of_lt (h.index i)

theorem jump (h : Bounded U s) {a : ℕ} (ha : a < U) :
    Bounded (U+1) {s with pc := a} :=
  ⟨Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt h.tag, fun i ↦ Nat.lt_succ_of_lt (h.index i)⟩

theorem instr (h : Bounded U s) (hi : ceiling i < U) (he : execInstr i s = some t) :
    Bounded (U+1) t := by
  cases i <;> simp only [ceiling, execInstr] at hi he
  case div => split at he <;> cases he; exact h.write _ _
  all_goals cases he
  all_goals try exact h.write _ _
  case addrConst => exact h.address _ (by omega)
  case addrCopy _ a => exact h.address _ (Nat.lt_succ_of_lt (h.index a))
  case incr _ a => exact h.address _ (Nat.succ_lt_succ (h.index a))
  case decr _ a => exact h.address _ (by have := h.index a; omega)
  case addrLoad _ a => exact h.address _ (Nat.lt_succ_of_lt (h.index (s.index a)))
  case addrStore _ a => exact h.address _ (Nat.lt_succ_of_lt (h.index a))
  case branchLT => exact h.jump (by split <;> omega)
  case branchAddrLT => exact h.jump (by split <;> omega)
  case jump => exact h.jump hi
  case halt =>
    exact ⟨Nat.lt_succ_of_lt h.pc, Nat.lt_succ_of_lt hi, fun j ↦ Nat.lt_succ_of_lt (h.index j)⟩

theorem next (h : Bounded U s) (hp : limit p < U) : Bounded (U+1) (advance p s) := by
  unfold advance
  cases he : step p s with
  | none => exact h.mono (Nat.le_succ _)
  | some t =>
    obtain ⟨_, i, hf, hx⟩ := fetch he
    exact h.instr ((ceiling_le (List.mem_of_getElem? hf)).trans_lt hp) hx

end Bounded

/-- Runtime cap independent of the scalar inputs. The first 2(m+d)+1
registers contain all possible output layouts of the LP program. -/
def cells (p : Program) (m d T : ℕ) := limit p + 4 + 2 * (m + d) + T

theorem orbit_bound {m d T j : ℕ} {xs : List ℚ} {p : Program} (hj : j ≤ T) :
    Bounded (cells p m d T) (orbit p (start [m,d] xs) j) := by
  have h (i : ℕ) : Bounded (cells p m d i) (orbit p (start [m,d] xs) i) := by
    induction i with
    | zero =>
      rw [orbit]
      exact ⟨show 0 < cells p m d 0 by unfold cells; omega,
        show 3 < cells p m d 0 by unfold cells; omega,
        fun _ ↦ start_bound.trans_lt (by unfold cells; omega)⟩
    | succ i ih => exact ih.next (by unfold cells; omega)
  exact (h j).mono (Nat.add_le_add_left hj _)

end GroupOptimization.GroupSFM.RAMSim
