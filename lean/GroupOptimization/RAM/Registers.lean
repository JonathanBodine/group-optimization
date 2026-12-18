import GroupOptimization.RAM.Addresses
import GroupOptimization.RAM.Interface

/-!
# Finite projections of the two RAM banks

The address bank, instruction pointer and halt tag are unary. Only
scalar registers contribute to the bit maximum. We compare the two
canonical rational bit conventions in both directions.
-/

namespace GroupOptimization.GroupSFM

open RAMSim OAI.Optimization.LinearProgramming.RAM GroupOptimization.RationalTape

namespace RAMSim

private theorem size_log (n : ℕ) : n.size ≤ n.log2 + 1 ∧ n.log2 ≤ n.size := by
  by_cases hz : n = 0
  · subst n; decide
  exact ⟨Nat.size_le.mpr ((Nat.log2_lt hz).mp (Nat.lt_succ_self _)),
    ((Nat.log2_lt hz).mpr (Nat.size_le.mp (le_refl _ : n.size ≤ n.size))).le⟩

theorem sizes (q : ℚ) : ratSize q ≤ ratBits q ∧ ratBits q ≤ ratSize q + 2 := by
  have := size_log q.num.natAbs
  have := size_log q.den
  unfold ratSize ratBits
  omega

end RAMSim

namespace Machine.Value

def control (s : Registers) : Value :=
  .pair (.idx s.pc) (.pair (.bit s.output.isSome) (.idx (s.output.getD 3)))

def bank (U : ℕ) (s : Registers) : Value :=
  .pair (.rats fun i : Fin U ↦ s.data i) (.vec U fun i ↦ .idx (s.index i))

def registers (U : ℕ) (s : Registers) := pair (control s) (bank U s)

variable {U B : ℕ} {s : Registers}

theorem registers_words (h : Bounded U s) :
    (registers U s).words ≤ U * U + 8 * U + 8 := by
  have hv : (∑ i : Fin U, (s.index i + 1)) ≤ U * U := by
    calc
      _ ≤ ∑ _i : Fin U, U := Finset.sum_le_sum fun i _ ↦ h.index i
      _ = _ := by simp
  have hp := h.pc
  have ht := h.tag
  simp only [registers, control, bank, words, rats_words]
  omega

theorem registers_width (U : ℕ) (h : scalarBound B s) :
    (registers U s).width ≤ B := by
  have hv : (rats (fun i : Fin U ↦ s.data i)).width ≤ B :=
    rats_width fun i ↦ (sizes _).1.trans (h i)
  simp only [registers, control, bank, width, max_le_iff]
  exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, hv,
    Finset.sup_le fun _ _ ↦ Nat.zero_le _⟩

end Machine.Value

end GroupOptimization.GroupSFM
