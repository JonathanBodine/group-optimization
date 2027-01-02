import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CyclicTest.CyclicOrder
import Mathlib.Analysis.Convex.GaugeRescale

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

/-- Lemma 9.4 (Uniform alternative over bases). The minimal exchange and the
interpolation have the same rank bound φ. Cyclic charts admit one alternative
uniformly over all bases. H extends the assignment Rᵢ ↦ Yᵢ from the row space. -/
theorem uniformAlternativeOverBases_aux_all (k : ℕ) :
    ∃ φ : ℕ,
      (∀ {R J I : Type} [Fintype R] [Fintype J] [Fintype I]
        (𝓡 : Matrix R J (ZMod 2)) (Y : Matrix R I (ZMod 2))
        (H : Bits J →ₗ[ZMod 2] Bits I), LinearIndependent (ZMod 2) 𝓡.row →
        (∀ i, H (𝓡 i) = Y i) →
        interpolation (Submodule.span (ZMod 2) (Set.range 𝓡.row)) H k φ) ∧
      (∀ {R J : Type} [Fintype R] [Fintype J] {n : ℕ}
        (𝓡 : Matrix R J (ZMod 2)) (Y : Matrix R (Fin n) (ZMod 2))
        (H : Bits J →ₗ[ZMod 2] Bits (Fin n)), LinearIndependent (ZMod 2) 𝓡.row →
        (∀ i, H (𝓡 i) = Y i) →
        uniform (Submodule.span (ZMod 2) (Set.range 𝓡.row)) H k φ) := by
  simp only [interpolation, uniform, sparseOnUnits, laminarOnUnits, units, basis,
    GraphicReadouts.CoordinateBasis, ← IsCoordinateBasis.pointwise_iff]
  refine ⟨Shared.Interpolation.pivotBound k, ?_, ?_⟩
  · intro R J I _ _ _ A Y H _ _
    let W := Submodule.span (ZMod 2) (Set.range A.row)
    constructor
    · intro D₀ D start stop fail earlier v base
      apply Shared.Interpolation.smallChange W H D D₀ k _ v base
      refine ⟨start, stop, fail, ?_⟩
      intro B mid u hu
      have ne : B ≠ D := by
        rintro rfl
        exact (lt_irrefl _) mid.2.2
      exact earlier B hu.1 ne mid.1 mid.2.1 u hu
    · intro fail D₀ start
      obtain ⟨D, minimal⟩ := Shared.Interpolation.findMinimal W H D₀ k start fail
      refine ⟨D, minimal.stop, minimal.fail, ?_⟩
      intro v w hv hw l fixed moved
      exact Shared.Interpolation.betweenTables W H D D₀ k minimal v w hv hw l fixed moved
  · intro R J _ _ n A Y H _ _
    apply Shared.Interpolation.uniform _ H (columnDiff n) k
    cases n with
    | zero =>
      refine (Submodule.finrank_le _).trans ?_
      simp
    | succ n =>
      exact Shared.Interpolation.transposeRank (gaps n) (cyclicDiff n)
        (Shared.Interpolation.cyclicTranspose n).1
        (Shared.CyclicTest.cyclicReading n).2.1

end GroupOptimization.DeltaModularIP.Disk
end
