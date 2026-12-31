import GeneralDeltaChallenges.InterpolationCoordinates
import GeneralDeltaIP.RepairCycle.Results
import GeneralDeltaIP.Binary.Duality

/-! # The transpose of cyclic differences has at most one lost dimension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem transposeRank : TransposeRank := by
  intro M _ d δ even adj
  let C := Submodule.span (ZMod 2) {(1 : Bits M)}
  have incl : LinearMap.ker δ ≤ C := by
    intro x hx
    rw [← dual_dual C]
    apply mem_dual.mpr
    intro y hy
    have total := mem_dual.mp hy 1 (Submodule.subset_span rfl)
    rw [one_dotProduct] at total
    obtain ⟨z,rfl⟩ := (even y).mpr total
    rw [dotProduct_comm,← adj,LinearMap.mem_ker.mp hx,zero_dotProduct]
  refine (Submodule.finrank_mono incl).trans ?_
  exact (finrank_span_le_ncard _ (Set.toFinite _)).trans_eq (Set.ncard_singleton _)

theorem adjoint [Fintype M] (d : Bits M →ₗ[ZMod 2] Bits M) :
    transposes d (LinearMap.toMatrix' d).vecMulLinear := by
  intro x y
  change x ᵥ* (LinearMap.toMatrix' d) ⬝ᵥ y = _
  rw [← dotProduct_mulVec,LinearMap.toMatrix'_mulVec]

theorem cyclicTranspose : CyclicTranspose := by
  intro n
  obtain ⟨_,even,full⟩ := cycleLaws n
  refine ⟨fun y ↦ ⟨?_,full y⟩,_,adjoint _⟩
  rintro ⟨x,rfl⟩
  exact even x

end GroupOptimization.GeneralDeltaIP.Interpolation
