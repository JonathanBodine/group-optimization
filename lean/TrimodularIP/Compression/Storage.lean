import TrimodularIP.Compression.Orbit

/-!
# Bit-machine state size in words and rational register width
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



variable {p : BitProgram} {c : p.Config}

def footprint (p : BitProgram) (b : ℕ) :=
  Fintype.card (Option (Fin p.states)) +
    ((p.stackCount * (b + b + 1) + p.stackCount + 1) + (b + b + 1) + 1) + 1

theorem words_bits {x : Word} {b : ℕ} (h : x.length ≤ b) :
    (bits x).words ≤ b+b+1 := by
  simpa [bits,Value.list,Value.words] using Nat.add_le_add_right
    (Nat.add_le_add h h) 1

theorem bounded {b : ℕ} (hc : Fits c b) :
    (view p c).words ≤ footprint p b := by
  have hp : (Value.idx (pcName p c.pc)).words ≤ Fintype.card (Option (Fin p.states)) :=
    (Fintype.equivFin _ c.pc).isLt
  have hs : (bank p c.store).words ≤ p.stackCount * (b+b+1) + p.stackCount + 1 := by
    have hd := Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦ words_bits (hc.2 s))
    simpa [bank,Value.words] using Nat.add_le_add_right
      (Nat.add_le_add_right hd p.stackCount) 1
  exact Nat.add_le_add_right (Nat.add_le_add hp
    (Nat.add_le_add_right (Nat.add_le_add hs (words_bits hc.1)) 1)) 1

theorem width_zero (c : p.Config) : (view p c).width = 0 := by
  simp [view,bank,bits,Value.list,Value.width]

end GroupOptimization.TrimodularIP.PriceReduction
