import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LongJumpPaths
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.PathsAcrossStrandCutHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor
open Shared in
/-- Corollary D.35 (Admissible paths). If the path-width of the finite bordered
charts is unbounded, every length n ≥ 3 occurs with the same border bound. -/
theorem admissiblePaths (h : ℕ)
    (unbounded : ∀ w : ℕ, ∃ (R C S T : Type) (_ : Fintype R) (_ : Fintype C)
      (_ : Fintype S) (_ : Fintype T) (B : ChartData R C S T),
      BorderedChart h B ∧ w < pathWidth (identityRowSpace B.A)) :
    ∀ n : ℕ, 3 ≤ n → ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T) (P : PathData n S T),
      AdmissiblePath h P := by
  rintro (_ | d) hn
  · omega
  -- Keep the borders on fixed alphabets before choosing the recurring pattern.
  have many (m : ℕ) : ∃ B : Border.Band (Fin (d+1)) (Fin d) (Fin h) (Fin h),
      Jump.path B ∧ Border.valid (Border.tile B m) := by
    have extract := if pos : 1 ≤ h ∧ 1 ≤ m then
        longJumpPaths h (d+1) m pos.1 hn pos.2
      else longJumpPaths_aux_all h (d+1) m hn
    obtain ⟨w, get⟩ := extract
    obtain ⟨R, C, S, T, _, _, _, _, B, good, wide⟩ := unbounded w
    obtain ⟨L, rows, cols, family, eq⟩ := get B good wide
    have jumps : Jump.path (d := d) (asBand L) := by
      intro i j
      have bit : ∀ a b : ZMod 2, a ≠ b ↔ a + b = 1 := by decide
      change L.Bplus i j ≠ L.Bminus i j ↔ _
      rw [bit, ← Matrix.add_apply, eq]
      simp [Ψ, Fin.ext_iff]
      tauto
    exact Timed.pad (asBand L) good.1 good.2.1 jumps
      (Track.uniformValid (asChart B) (asBand L) rows cols (validChart B good.2.2)
        family.1 family.2.1 (recurringBlocks B L rows cols family))
  obtain ⟨B, path, freq⟩ := Timed.chooseBand h d many
  let Q := Timed.fromBand B
  let P : PathData (d+1) (Fin h) (Fin h) :=
    ⟨of Q.base, of Q.jump, of Q.out, (of Q.feed)ᵀ⟩
  refine ⟨Fin h, Fin h, inferInstance, inferInstance, P,
    ⟨by simp, by simp, (admissibleTimed_iff P).mpr (Timed.readBand B freq)⟩, ?_⟩
  ext i j
  change (Timed.fromBand B).jump i j = _
  rw [Timed.readPath B path i j]
  simp [Ψ, Fin.ext_iff]

end GroupOptimization.DeltaModularIP
end
