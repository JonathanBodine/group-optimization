import Challenges.DeltaModularIP.Shared.Disks
import GraphMinor.Compute.SpecsCrossingReductionProved
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Order.Ideal
import Mathlib.Topology.Compactness.Lindelof

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

/-- Appendix D.7 (F5), Connectivity of minors and nearby spaces. A minor
cannot increase the order of a restricted cut. Distance t changes the order
of any cut by at most 2t. -/
theorem connectivityOfMinors {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E) :
    (∀ (E' : Set E) (V' : BinarySpace E'), MinorOn V E' V' →
      conn V' (Subtype.val ⁻¹' Y) ≤ conn V Y) ∧
    ∀ (V' : BinarySpace E) (t : ℕ), dist V V' ≤ t →
      |(conn V Y : ℤ) - conn V' Y| ≤ 2 * (t : ℤ) := by
  constructor
  · rintro E' W ⟨D, h, rfl⟩
    let f := Set.inclusion h
    let e := Equiv.ofInjective f (Set.inclusion_injective h)
    let T : Set D := Subtype.val ⁻¹' Y
    let U := Shared.Binary.sectionSpace V D
    have changeLabels : U.map (read (ZMod 2) f) =
        Shared.Replication.copies (Shared.Binary.project U (Set.range f)) e := by
      rw [Shared.Replication.copies, Shared.Binary.project, ← Submodule.map_comp]
      rfl
    rw [conn_eq, conn_eq]
    change Shared.Binary.cutOrder (U.map (read (ZMod 2) f))
      (e ⁻¹' (Subtype.val ⁻¹' T)) ≤ _
    rw [changeLabels, Shared.Binary.cutOrder_equiv]
    exact (Shared.Binary.cutOrder_project_le U (Set.range f) T).trans
      (Shared.Binary.cutOrder_section_le V D Y)
  intro W t ht
  have h₁ := Shared.Binary.cutOrder_le_add_two_mul_distance V W Y
  have h₂ := Shared.Binary.cutOrder_le_add_two_mul_distance W V Y
  rw [Shared.Binary.distance_comm W V] at h₂
  rw [dist_eq] at ht
  rw [conn_eq, conn_eq, abs_le]
  omega

end GroupOptimization.DeltaModularIP
end
