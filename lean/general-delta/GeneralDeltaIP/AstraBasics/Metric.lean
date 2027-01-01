import GeneralDeltaChallenges.AstraBasics
import GeneralDeltaIP.Paper2.Metric
import GeneralDeltaIP.Regularity.Closure
import GeneralDeltaIP.Nested.Results
import GroupOptimization.GroupConstrainedIP.Lemmas.LinearProgrammingAndFiniteIntervals

/-! # Lemmas 2.1–2.3. Distance, regularity and integral lattices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Module Saturation

private theorem dual_sum {K E : Type} [Field K] [Fintype E] (U V : Submodule K (E → K)) :
    codimSum (dual U) (dual V) = codimSum U V :=
  (Paper.S2.metricLaws U V V U V LinearMap.id).2.2.2.1

private theorem project_sum {K E : Type} [Field K] [Fintype E] (U V : Submodule K (E → K))
    (S : Set E) : codimSum (project U S) (project V S) ≤ codimSum U V :=
  Nat.add_le_add (deficit_map_le U V (restrictCoords K S))
    (deficit_map_le V U (restrictCoords K S))

theorem distances : Distances := by
  refine ⟨Paper.S2.metricLaws, ?_⟩
  intro K E _ _ U V S
  refine ⟨distance_project_le U V S, distance_sectionSpace_le U V S, project_sum U V S, ?_⟩
  rw [← dual_sum, dual_sectionSpace, dual_sectionSpace, ← dual_sum U V]
  exact project_sum (dual U) (dual V) S

theorem regularSpaces : RegularSpaces := by
  intro E _ U V S
  refine ⟨fun h ↦ ⟨h.dual, h.project S, h.sectionSpace S⟩, regularDistance_dual U,
    regularDistance_project_le U S, regularDistance_sectionSpace_le U S, ?_⟩
  have h := regularDistance_triangle U V
  have k := regularDistance_triangle V U
  rw [distance_comm] at k
  rw [abs_le]
  omega

theorem latticeDuality : LatticeDuality := by
  refine ⟨Intersection.nested, fun b ↦ Intersection.primitive_rows b, ?_, ?_⟩
  · intro E _ L
    exact ⟨Cap.rho_dual L, modTwo_dual L, fun _ _ a b e ↦ a.normalized_complementary b e⟩
  intro n r A L h c hc i
  rw [h.rho_eq_mu]
  exact (circuitEntries.1 _ _ ⟨r, Aᵀ, rfl⟩).2 c hc i

end GroupOptimization.GeneralDeltaIP.Astra
