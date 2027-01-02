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

theorem projectionRanks_aux_add {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E) :
    conn V Y + finrank (ZMod 2) V = rankOn V Y + rankOn V Yᶜ := by
  rw [conn_eq]
  exact Shared.Binary.cutOrder_add_finrank V Y

theorem projectionRanks_aux_forms {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E) :
    finrank (ZMod 2) (forms V Y) = rankOn V Y := by
  let f := (read (ZMod 2) (Subtype.val : Y → E)).comp V.subtype
  have hr : LinearMap.range f = proj V Y := by
    unfold f
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have hk : (forms V Y).dualCoannihilator = LinearMap.ker f := by
    rw [SetLike.ext'_iff, forms, Submodule.coe_dualCoannihilator_span]
    ext x
    simp only [Set.mem_ofPred_eq, Set.forall_mem_image, SetLike.mem_coe, LinearMap.mem_ker]
    exact ⟨fun h ↦ funext fun i ↦ h i.property, fun h _ hi ↦ congrFun h ⟨_,hi⟩⟩
  have hs := Subspace.finrank_add_finrank_dualCoannihilator_eq (forms V Y)
  rw [hk, ← f.finrank_range_add_finrank_ker, hr] at hs
  exact Nat.add_right_cancel hs

private theorem projectionRanks_aux_project {E : Type} (V : BinarySpace E) (D Y : Set E) :
    rankOn (proj V D) (Subtype.val ⁻¹' Y) = rankOn V (D ∩ Y) := by
  let f : ↥((Subtype.val : D → E) ⁻¹' Y) → E := fun x ↦ x.val.val
  have hf : D ∩ Y = Set.range f := by
    ext x
    exact ⟨fun h ↦ ⟨⟨⟨x,h.1⟩,h.2⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact ⟨y.val.property,y.property⟩⟩
  unfold rankOn Reduction.r
  rw [hf, proj_eq V (Set.range f), Shared.Trace.finrank_project_range,
    proj, proj, ← Submodule.map_comp]
  rfl

theorem projectionRanks_aux_cut {E : Type} [Fintype E] (V : BinarySpace E) (D Y : Set E) :
    conn (proj V D) (Subtype.val ⁻¹' Y) + rankOn V D =
      rankOn V (D ∩ Y) + rankOn V (D ∩ Yᶜ) := by
  have h := projectionRanks_aux_add (proj V D) (Subtype.val ⁻¹' Y)
  rw [← Set.preimage_compl, projectionRanks_aux_project, projectionRanks_aux_project] at h
  exact h

end GroupOptimization.DeltaModularIP
end
