import GroupOptimization.Tape.Machine
import GroupOptimization.Tape.Input
import GroupOptimization.Tape.Integral
import GroupOptimization.RAM.Simulation
import GroupOptimization.TU.LaminarTreeAlg

/-!
# Charged transfer of the signed regular decomposition

The program reads two dimensions and a ternary input matrix in the
standard arithmetic representation. It first assembles TreePaths's binary
word, simulates the bit machine of LaminarTrees for its polynomial allowance,
then parses the integral fields of the output. The trial version has
a bounded run even off the TU promise. Only on that promise and for
nonempty column sets do we identify the result with a certified tree.
-/

namespace GroupOptimization.GroupSFM.Machine

open Polyhedra

namespace Run

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ u, Mat ℤ (m u) (n u)}

theorem decomposeTrials (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .mat ((A u).map Int.cast)))
    (ht : ∀ u i j, Ternary (A u i j)) :
    ∃ z : Ω → List ℤ, SP E (fun u ↦ .list (fun v : ℤ ↦ .rat v) (z u)) ∧
      ∀ u, 1 ≤ n u → TotallyUnimodular (A u) →
        ∃ o : LaminarTrees.Output, o.Correct (A u) ∧ (z u).map Int.cast = (o.encode (n u)).2 := by
  obtain ⟨_, B, _, C, d, _, _, _, _, _, hB⟩ := LaminarTrees.main
  have hb := (const E C).mul ((((one E).add ha.len).add hn).powIndex d)
  have ho := bitMachine B (matrixWord hn ha ht) hb
  refine ⟨_, ho.outputIntegers, fun u hp hu ↦ ?_⟩
  obtain ⟨o, _, _, hc, _, _, _, _, t, hl, hh, hy⟩ := hB _ _ _ hp (ht u) hu
  refine ⟨o, hc, ?_⟩
  rw [Tape.run, Turing.MultiTapeTM.runFrom_eq_of_halt _ _ hl hh, hy, Tape.decode_output]

end Run
end GroupOptimization.GroupSFM.Machine
