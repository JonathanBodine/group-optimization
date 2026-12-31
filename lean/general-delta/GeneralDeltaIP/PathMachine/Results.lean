import GeneralDeltaChallenges.PathTape
import GroupOptimization.TU.TreePathRecognition
import GroupOptimization.Tape.Machine
import GroupOptimization.Tape.Input
import GroupOptimization.RAM.Simulation

/-! # Reading the public result of the signed path recognition machine -/

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Matrix GroupSFM GroupSFM.Machine TreePaths

private theorem phase_witness {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ}
    {support signs : IntegerTape.Program} {t u : IntegerTape.Trace}
    {mid : IntegerTape.Store} {out : TreePaths.Output}
    (phase : PhaseResult B support signs t u mid out) :
    witness B (publicResult out t u) := by
  by_cases reject : out = rejected
  · exact Or.inl ⟨phase.1 reject, by rw [publicResult, ite_eq_left reject]; rfl⟩
  rw [publicResult, ite_eq_right reject]
  obtain ⟨_, failure | success⟩ := phase.2
  · exact (reject failure.2.2.2.2).elim
  obtain ⟨T, P, _, _, _, _, _, _, _, ok | conflict⟩ := success
  · obtain ⟨x, y, _, tree, eq, result⟩ := ok
    exact Or.inr ⟨reorient T x, reorient P y, tree, eq, result⟩
  exact (reject conflict.2).elim

theorem machine : Machine := by
  intro Ω E r n B cols data valid
  obtain ⟨_, _, _, tm, _, c, d, _, _, _, run⟩ := TreePaths.main
  have exists_out (i : Ω) : ∃ o, tm.returns (inputBits (B i)) (outputBits o)
      (c * (1 + r i + n i) ^ d) ∧ witness (B i) o := by
    obtain ⟨t, _, u, halt, _, _, _, phase, _, ret⟩ := (run _ _ (B i) (valid i)).2
    exact ⟨publicResult halt.result t u, ret, phase_witness phase⟩
  choose o returns correct using exists_out
  have src := Run.matrixWord cols data valid
  have clock := (Run.const E c).mul ((((Run.one E).add data.len).add cols).powIndex d)
  exact ⟨o, Run.bitMachineReturns tm src clock returns, correct⟩

end GroupOptimization.GeneralDeltaIP.PathTest
