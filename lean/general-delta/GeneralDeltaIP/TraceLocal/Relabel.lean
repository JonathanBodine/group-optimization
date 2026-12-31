import GeneralDeltaIP.Cost.Basic
import GeneralDeltaIP.Replication.Read

/-! # Cost and cut order under bijective changes of labels -/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module Replication

variable {K X Y : Type} [Field K] (e : X ≃ Y)

theorem finrank_copies_equiv (U : Submodule K (Y → K)) :
    finrank K (copies U e) = finrank K U :=
  (Submodule.equivMapOfInjective _ (read_injective e.surjective) U).finrank_eq.symm

theorem codimSum_equiv (U V : Submodule K (Y → K)) :
    codimSum (copies U e) (copies V e) = codimSum U V := by
  have hinf (A B : Submodule K (Y → K)) : copies A e ⊓ copies B e = copies (A ⊓ B) e :=
    (Submodule.map_inf _ (read_injective e.surjective)).symm
  unfold codimSum deficit
  rw [hinf U V,hinf V U]
  simp only [finrank_copies_equiv]

theorem finrank_project_equiv (U : Submodule K (Y → K)) (S : Set Y) :
    finrank K (project (copies U e) (e ⁻¹' S)) = finrank K (project U S) := by
  let f : ↥(e ⁻¹' S) ≃ S := e.subtypeEquivOfSubtype (p := (· ∈ S))
  rw [← finrank_copies_equiv f (project U S),project,project,copies,copies,
    ← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem cutOrder_equiv (U : Submodule K (Y → K)) (S : Set Y) :
    cutOrder (copies U e) (e ⁻¹' S) = cutOrder U S := by
  rw [cutOrder,← Set.preimage_compl,finrank_project_equiv,finrank_project_equiv,
    finrank_copies_equiv,cutOrder]

variable (U : Submodule (ZMod 2) (Y → ZMod 2))

theorem regular_copies_equiv_iff : Regular (copies U e) ↔ Regular U := by
  refine ⟨fun h ↦ ?_,regular e⟩
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  rw [← copies_leftInverse U hr]
  exact regular e.symm h

private theorem regularCost_equiv_le : regularCost (copies U e) ≤ regularCost U := by
  obtain ⟨R,hR,he⟩ := exists_min_cost U
  exact (regularCost_le _ (regular e hR)).trans_eq ((codimSum_equiv e U R).trans he)

theorem regularCost_equiv : regularCost (copies U e) = regularCost U := by
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  refine le_antisymm (regularCost_equiv_le e U) ?_
  simpa only [copies_leftInverse _ hr] using regularCost_equiv_le e.symm (copies U e)

end GroupOptimization.GeneralDeltaIP.Binary
