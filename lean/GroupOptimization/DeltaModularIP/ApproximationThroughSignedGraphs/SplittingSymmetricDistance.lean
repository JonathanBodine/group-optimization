import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

/-- Lemma 10.1 (Splitting the symmetric distance). Projecting onto X and taking
the section on its complement costs at most the original symmetric distance. -/
theorem splittingSymmetricDistance {K E : Type} [Field K] [Fintype E]
    (U U' : Submodule K (E → K)) (X : Set E) :
    dsym (proj U X) (proj U' X) + dsym (sect U Xᶜ) (sect U' Xᶜ) ≤ dsym U U' := by
  have h := Shared.Binary.codimSum_section_project_le U U' Xᶜ
  rw [compl_compl, add_comm] at h
  exact h

end GroupOptimization.DeltaModularIP
end
