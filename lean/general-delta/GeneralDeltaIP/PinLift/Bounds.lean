import GeneralDeltaChallenges.Frame
import GeneralDeltaIP.LiftRestriction.Results

/-! # Bounds for the two equation spaces after restriction

Full minors bound normalized minors even for a presentation with
nontrivial content. Projection can decrease rank but cannot raise the
largest normalized minor.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Cap Replication Finset

variable {N h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem MaxMinors.full (s : MaxMinors T d) : LinearIndependent ℚ (overQ T).row := by
  obtain ⟨I, hi⟩ := s.pivot
  apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ T)ᵀ).mpr
  refine ⟨I, ?_⟩
  rw [← transpose_submatrix, det_transpose]
  change ((T.submatrix id I).map fun z ↦ (z : ℚ)).det ≠ 0
  rw [← Int.cast_det]
  exact_mod_cast hi

theorem MaxMinors.cap (s : MaxMinors T d) : rho (rowSpace T) ≤ d :=
  rho_le_iff.mpr ⟨_, T, ⟨s.full, rfl⟩, fun J ↦ (Nat.div_le_self _ _).trans (s.bound J)⟩

theorem Frame.top_cap (s : Frame T W d) : rho (rowSpace T) ≤ d := s.top.cap

theorem Frame.stack_minors (s : Frame T W d) : MaxMinors (stack T W) d := by
  constructor
  · obtain ⟨I, hi⟩ := s.joint.pivot
    refine ⟨I ∘ finSumFinEquiv.symm, ?_⟩
    rw [← StackedBound.pivot_det]
    simpa [Function.comp_def] using hi
  intro J
  rw [← StackedBound.pivot_det]
  exact s.joint.bound _

theorem Frame.joint_cap (s : Frame T W d) : rho (rowSpace T ⊔ rowSpace W) ≤ d := by
  rw [← Complement.stack_space]
  exact s.stack_minors.cap

private theorem project_cap (U : Submodule ℚ (Fin N → ℚ)) (F : Finset (Fin N)) :
    rho (copies U (F.orderEmbOfFin rfl)) ≤ rho U := by
  have eq : copies U (F.orderEmbOfFin rfl) =
      copies (Binary.project U (F : Set (Fin N))) (F.orderIsoOfFin rfl) := by
    rw [copies, copies, Binary.project, ← Submodule.map_comp]
    rfl
  rw [eq, rho_copies (F.orderIsoOfFin rfl).surjective]
  exact rho_project_le _ _

theorem Frame.restricted_top_cap (s : Frame T W d) (F : Finset (Fin N)) :
    rho (rowSpace (restrictCols F T)) ≤ d := by
  have eq : rowSpace (restrictCols F T) = copies (rowSpace T) (F.orderEmbOfFin rfl) :=
    span_read _ _
  exact (congrArg rho eq).trans_le ((project_cap _ F).trans s.top_cap)

theorem Frame.restricted_cap (s : Frame T W d) (F : Finset (Fin N)) :
    rho (rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W)) ≤ d := by
  have eq : rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W) =
      copies (rowSpace T ⊔ rowSpace W) (F.orderEmbOfFin rfl) := by
    rw [copies, Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·) (span_read T _) (span_read W _)
  exact (congrArg rho eq).trans_le ((project_cap _ F).trans s.joint_cap)

end GroupOptimization.GeneralDeltaIP.Gain
