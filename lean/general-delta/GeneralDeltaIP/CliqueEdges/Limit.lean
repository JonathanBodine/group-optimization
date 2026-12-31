import GeneralDeltaIP.CliqueEdges.Results
import GeneralDeltaIP.CliqueOrder.Results

/-! # A uniform cell limit independent of the order of the clique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

theorem limitEdges : LimitEdges := by
  intro E _ U n q P spec S b order other
  have minor := (minorOrder U n q P spec S).trans order
  have rank := cutOrder_add_finrank (gradient n) (q ⁻¹' S)
  change _ + _ = edgeRank (q ⁻¹' S) + edgeRank (q ⁻¹' S)ᶜ at rank
  have le : edgeRank (q ⁻¹' S) ≤ b+2 := by
    rcases eitherSpans n (q ⁻¹' S) with left|right <;> omega
  have eq : Set.range q ∩ S = q '' (q ⁻¹' S) := by
    ext e
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩
      exact ⟨a,h,rfl⟩
    rintro ⟨a,h,rfl⟩
    exact ⟨⟨a,rfl⟩,h⟩
  rw [eq,Set.ncard_image_of_injective _ spec.1]
  exact (countEdges n _).trans (Nat.pow_le_pow_right (by decide) le)

end GroupOptimization.GeneralDeltaIP.Clique
