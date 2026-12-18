import GroupOptimization.Recognition.ExtraProgram
import GroupOptimization.Tape.Decompose

/-!
# Access to the full signed decomposition

On ternary inputs we can run the program for the LaminarTrees time bound
and always read a typed candidate. The proof that this candidate is
correct uses the TU hypothesis. Runtime, token decoding and all cursor
bounds are independent of that hypothesis.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Polyhedra Recognition

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {A : ∀ u, Mat ℤ (m u) (n u)}

theorem decompositionTrials (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .mat ((A u).map Int.cast)))
    (ht : ∀ u i j, Ternary (A u i j)) :
    ∃ o : Ω → LaminarTrees.Output, SP E (fun u ↦ .decomposition (o u)) ∧
      ∀ u, 1 ≤ n u → TotallyUnimodular (A u) → (o u).Correct (A u) := by
  obtain ⟨z, hz, hv⟩ := decomposeTrials hn ha ht
  refine ⟨_, hz.parseOutput, fun u hp hu ↦ ?_⟩
  obtain ⟨o, hc, he⟩ := hv u hp hu
  have hx : pack (o.encode (n u)).2 = z u := by
    rw [← he]
    simp [pack, Function.comp_def]
  rw [← hx, parse_round hp o hc]
  exact hc

end GroupOptimization.GroupSFM.Machine.Run
