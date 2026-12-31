import GeneralDeltaChallenges.ExteriorVertex
import GeneralDeltaIP.RepairProduct.Results
import GeneralDeltaIP.InterpolationGap.Results
import GeneralDeltaIP.Binary.Metric

/-! # Repair bounds under identification of boundary vertices -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Matrix Binary Relations PairRepair Interpolation Replication
open scoped Classical

theorem pushDot : PushDot := by
  intro M N _ _ p x y
  change x ᵥ* (LinearMap.toMatrix' (read (ZMod 2) p)) ⬝ᵥ y = _
  rw [← dotProduct_mulVec, LinearMap.toMatrix'_mulVec]

private theorem dual_image {I J : Type} [Fintype I] [Fintype J] (U : Space I)
    (f : Bits I →ₗ[ZMod 2] Bits J) (g : Bits J →ₗ[ZMod 2] Bits I)
    (adj : ∀ x y, f x ⬝ᵥ y = x ⬝ᵥ g y) : dual (U.map f) = (dual U).comap g := by
  ext y
  rw [Submodule.mem_comap, mem_dual, mem_dual]
  constructor
  · exact fun h x hx ↦ (adj x y).symm.trans (h _ ⟨x,hx,rfl⟩)
  rintro h _ ⟨x,hx,rfl⟩
  exact (adj x y).trans (h x hx)

theorem pushDual : PushDual := by
  intro E M N _ _ _ p T
  have adj (x : Bits (E ⊕ M)) (y : Bits (E ⊕ N)) :
      boundaryMap E (push p) x ⬝ᵥ y = x ⬝ᵥ boundaryMap E (read (ZMod 2) p) y := by
    rw [dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact congrArg (phys E M x ⬝ᵥ phys E N y + ·)
      (pushDot p (marks E M x) (marks E N y))
  have eq := dual_image (dual T) _ _ adj
  rw [dual_dual] at eq
  rw [restrictTo, ← eq, dual_dual]
  rfl

theorem pushPairs : PushPairs := by
  intro M N _ _ p U gen
  rw [generatedDual, dual_image U _ _ (pushDot p)]
  intro x hx y hy
  exact (generatedDual U).mp gen (read (ZMod 2) p x) hx (read (ZMod 2) p y) hy

theorem pushRepair : PushRepair := by
  rintro E M N _ _ _ p T k ⟨R,even,gen,cost⟩
  refine ⟨gaps R (push p),?_,?_,(distance_map_le T R _).trans cost⟩
  · rintro _ ⟨x,hx,rfl⟩
    change ∑ i, push p (marks E M x) i = 0
    rw [← dotProduct_one, pushDot]
    change marks E M x ⬝ᵥ 1 = 0
    rw [dotProduct_one]
    exact even x hx
  intro S
  rw [attainable_gaps]
  exact pushPairs p _ (gen S)

theorem restrictVertex : RestrictVertex := by
  intro E M N _ _ _ p T k h
  rw [pushDual]
  exact pushRepair p _ k h

end GroupOptimization.GeneralDeltaIP.Exterior
