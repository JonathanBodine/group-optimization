import GeneralDeltaChallenges.LinearWidth
import GeneralDeltaIP.Binary.CutOrder

/-! # An optimal ordering and cuts of prescribed sizes -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module

variable {K ι : Type} [Field K] [Fintype ι]
variable (U : Submodule K (ι → K))

theorem linearAtMost_finrank : LinearAtMost U (finrank K U) :=
  ⟨Fintype.equivFin ι,fun _ ↦ cutOrder_le_finrank U _⟩

theorem linearAtMost_linearWidth : LinearAtMost U (linearWidth U) :=
  Nat.sInf_mem (s := {w | LinearAtMost U w}) ⟨_,linearAtMost_finrank U⟩

theorem linearWidth_le_iff {w : ℕ} : linearWidth U ≤ w ↔ LinearAtMost U w := by
  obtain ⟨e,he⟩ := linearAtMost_linearWidth U
  exact ⟨fun h ↦ ⟨e,fun k ↦ (he k).trans h⟩,Nat.sInf_le (s := {w | LinearAtMost U w})⟩

theorem linearWidth_le_finrank : linearWidth U ≤ finrank K U :=
  (linearWidth_le_iff U).mpr (linearAtMost_finrank U)

theorem linearWidth_le_card : linearWidth U ≤ Nat.card ι := by
  apply (linearWidth_le_finrank U).trans
  simpa only [Nat.card_eq_fintype_card,finrank_pi] using U.finrank_le

@[simp] theorem linearWidth_dual : linearWidth (dual U) = linearWidth U := by
  simp only [linearWidth,LinearAtMost,cutOrder_dual]

/-- In the optimal ordering the prefix of length `k` has exactly `k`
labels. This includes both the empty prefix and the entire label set. -/
theorem linearWidth_bisect (k : ℕ) (hk : k ≤ Nat.card ι) :
    ∃ S : Set ι, Nat.card S = k ∧ cutOrder U S ≤ linearWidth U := by
  obtain ⟨e,he⟩ := linearAtMost_linearWidth U
  rw [Nat.card_eq_fintype_card] at hk
  let S : Set ι := {i | (e i).val < k}
  refine ⟨S,?_,he k⟩
  let f : S ≃ Fin k :=
    { toFun := fun i ↦ ⟨(e i.val).val,i.property⟩
      invFun := fun j ↦ ⟨e.symm (j.castLE hk),by
        change (e (e.symm _)).val < k
        rw [e.apply_symm_apply]
        exact j.isLt⟩
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun j ↦ Fin.ext (congrArg (@Fin.val (Fintype.card ι))
        (e.apply_symm_apply (j.castLE hk))) }
  exact (Nat.card_congr f).trans (Nat.card_fin k)

end GroupOptimization.GeneralDeltaIP.Binary
