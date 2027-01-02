import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.BoundaryTestsHelpers
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Finish

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

open private longVectors_aux_limit from GroupOptimization.DeltaModularIP.GraphicReadouts

/-- Theorem 9.7 (Boundary tests). For graphs of maps with even outputs, t ≤ 3 spd* and
spd* ≤ 4 t. Bounded t gives an even pair-generating repair of an even relation, and
bounded spd* gives an even map sending elementary vectors to weight at most two.
On grids of side at least two with at most k layers, perimeter readings P give bounded
sparse distance of the cyclic differences of P or bounded laminar distance of P.
Apex readings M give bounded sparse distance of M itself. The bounds depend only on k. -/
theorem boundaryTests :
    (∃ b₀ b₁ : ℕ → ℕ, ∀ {E O : Type} [Fintype E] [Fintype O],
      (∀ (T : BinarySpace E) (P : Bits E →ₗ[ZMod 2] Bits O),
        let S := display T P
        evenOutputs S →
          (∀ a, starBound S a → GraphicReadouts.t S ≤ 3*a) ∧
          (∀ t, GraphicReadouts.t S ≤ t → starBound S (4*t)) ∧
          (∀ a, starBound S a → ∃ T' P', PairMap T' P' ∧ dist S (display T' P') ≤ b₁ a)) ∧
      (∀ (S : BinarySpace (E ⊕ O)) t₀, evenOutputs S → GraphicReadouts.t S ≤ t₀ → admitsError S (b₀ t₀))) ∧
    (∀ k : ℕ, ∃ c₂ : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (P : J → Bits (Rim n)),
      layerBound (perimeterReadings P) k → alternative (n := 4*n+3) P c₂) ∧
    (∀ k : ℕ, ∃ c₃ : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (M : J → Bits (Fin (n+1))),
      2 ≤ n+1 → layerBound (apexReadings M) k → spdLE M Set.univ c₃) := by
  refine ⟨⟨Shared.PairRepair.repairCost,
    fun a ↦ 2 * Shared.PairRepair.repairCost (3*a), ?_⟩,
    ?_, ?_⟩
  · intro E O _ _
    constructor
    · intro T P S even
      simp only [boundaryTests_aux_tableCost, longVectors_aux_limit]
      refine ⟨fun a ↦ Shared.PairRepair.tableBound S a
        (Shared.PairRepair.displaySpec T P).1, ?_, ?_⟩
      · exact Shared.PairRepair.tableConverse S
      · intro a small
        obtain ⟨T', P', pair, near, _⟩ :=
          Shared.PairRepair.displayBound T P a even small
        exact ⟨T', P', pair, near⟩
    · intro S t even small
      exact Shared.PairRepair.evenRepair S t even ((longVectors_aux_limit S t).mp small)
  · intro k
    obtain ⟨b, bound⟩ := Shared.SquareTest.perimeter k
    refine ⟨b, fun P limited ↦ ?_⟩
    simp only [layerBound, perimeterReadings, boundaryTests_aux_difference] at limited
    exact bound P limited
  · intro k
    obtain ⟨b, bound⟩ := Shared.SquareTest.spokes k
    refine ⟨b, fun M _ limited ↦ ?_⟩
    simp only [layerBound, apexReadings, boundaryTests_aux_difference] at limited
    exact bound M limited

end GroupOptimization.DeltaModularIP.Disk
end
