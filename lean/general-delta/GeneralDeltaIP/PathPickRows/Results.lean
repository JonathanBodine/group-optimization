import GeneralDeltaChallenges.PathBasis
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases

/-! # Selecting independent vertex rows at a prescribed column basis -/

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Matrix Module Function GroupConstrainedIP

theorem pickRows : PickRows := by
  intro m n r G s bij
  let A := G.incidence.map (Int.castRingHom (ZMod 2))
  let B := A.submatrix id s
  let read : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun x ↦ x ∘ s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have span : Submodule.span (ZMod 2) (Set.range B.row) = ⊤ := by
    have eq : B.row = read ∘ A.row := rfl
    rw [eq, Set.range_comp, ← Submodule.map_span]
    apply top_unique
    intro y _
    obtain ⟨x, hx⟩ := bij.2 y
    exact ⟨x.val, x.property, hx⟩
  have independent : LinearIndependent (ZMod 2) B.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← rank_eq_finrank_span_cols, rank_eq_finrank_span_row, span,
      finrank_top, finrank_pi]
  obtain ⟨f, nz⟩ := (MinorBounds.independent_iff_square B).mp independent
  refine ⟨f, ?_, nz⟩
  intro i j eq
  by_contra ne
  exact nz (det_zero_of_row_eq ne (by ext; simp [eq]))

end GroupOptimization.GeneralDeltaIP.PathTest
