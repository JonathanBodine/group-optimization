import GeneralDeltaIP.Width.Basic
import GeneralDeltaIP.TraceLocal.Relabel

/-! # Pulling a layout back along an injection of labels -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

open Replication

variable {K ι κ : Type} [Field K] [Fintype ι]
  {U : Submodule K (ι → K)} {V : Submodule K (κ → K)} {w : ℕ} {S : Set ι}

/-- One transport argument covers both relabelling and restriction.
Subtrees which lose all their labels are still legal. -/
theorem Layout.preimage (h : Layout U w S) {f : κ → ι} (hf : Function.Injective f)
    (hc : ∀ X, cutOrder V (f ⁻¹' X) ≤ cutOrder U X) : Layout V w (f ⁻¹' S) := by
  induction h with
  | @leaf S hs hcut =>
    let e : ↥(f ⁻¹' S) → S := fun x ↦ ⟨f x, x.property⟩
    have hi : Function.Injective e :=
      fun _ _ he ↦ Subtype.ext (hf (congrArg Subtype.val he))
    exact .leaf ((Nat.card_le_card_of_injective e hi).trans hs) ((hc S).trans hcut)
  | @fork S T hd _ _ hcut ih it =>
    have h := (hc (S ∪ T)).trans hcut
    rw [Set.preimage_union] at h ⊢
    exact .fork (hd.preimage f) ih it h

theorem branchWidth_copies_le (e : κ ≃ ι) (U : Submodule K (ι → K)) :
    branchWidth (copies U e) ≤ branchWidth U :=
  branchWidth_le_of_layout (Layout.preimage (branchAtMost_width U) e.injective
    (fun S ↦ (cutOrder_equiv e U S).le))

theorem branchWidth_equiv [Fintype κ] (e : κ ≃ ι) (U : Submodule K (ι → K)) :
    branchWidth (copies U e) = branchWidth U := by
  apply le_antisymm (branchWidth_copies_le e U)
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  simpa only [copies_leftInverse _ hr] using branchWidth_copies_le e.symm (copies U e)

end GroupOptimization.GeneralDeltaIP.Binary
