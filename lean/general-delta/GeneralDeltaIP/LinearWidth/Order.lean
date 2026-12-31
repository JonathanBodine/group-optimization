import GeneralDeltaIP.LinearWidth.Basic
import GeneralDeltaIP.LinearWidth.Restrict

/-! # Compressing the order on surviving labels

Number an injected subset by its induced order. Every new prefix is
the preimage of an old prefix. Thus a pointwise comparison of cuts
along an injection gives a comparison of linear widths.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]

theorem exists_prefix_order {n : ℕ} (f : ι → Fin n) (hf : Function.Injective f) :
    ∃ e : ι ≃ Fin (Fintype.card ι), ∀ k : ℕ, ∃ l : ℕ,
      ∀ i, (e i).val < k ↔ (f i).val < l := by
  let := LinearOrder.lift' f hf
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  refine ⟨e.toEquiv,fun k ↦ ?_⟩
  by_cases hk : k < Fintype.card ι
  · let j : Fin (Fintype.card ι) := ⟨k,hk⟩
    refine ⟨(f (e.symm j)).val,fun i ↦ ?_⟩
    change e i < j ↔ i < e.symm j
    rw [← e.lt_iff_lt (x := i),e.apply_symm_apply]
  · exact ⟨n,fun i ↦ iff_of_true ((e i).isLt.trans_le (not_lt.mp hk)) (f i).isLt⟩

theorem linearWidth_le_of_cuts {U : Submodule K (ι → K)} {V : Submodule K (κ → K)}
    (f : κ → ι) (hf : Function.Injective f) (h : ∀ X, cutOrder V (f ⁻¹' X) ≤ cutOrder U X) :
    linearWidth V ≤ linearWidth U := by
  obtain ⟨e,he⟩ := linearAtMost_linearWidth U
  obtain ⟨g,hg⟩ := exists_prefix_order (e ∘ f) (e.injective.comp hf)
  refine (linearWidth_le_iff V).mpr ⟨g,fun k ↦ ?_⟩
  obtain ⟨l,hl⟩ := hg k
  rw [show {i | (g i).val < k} = f ⁻¹' {i | (e i).val < l} from Set.ext hl]
  exact (h _).trans (he l)

variable (U : Submodule K (ι → K)) (S : Set ι) [Fintype S]

theorem linearWidth_project_le : linearWidth (project U S) ≤ linearWidth U :=
  linearWidth_le_of_cuts Subtype.val Subtype.val_injective (fun X ↦ cutOrder_project_le U S X)

theorem linearWidth_section_le : linearWidth (sectionSpace U S) ≤ linearWidth U :=
  linearWidth_le_of_cuts Subtype.val Subtype.val_injective (fun X ↦ cutOrder_section_le U S X)

end GroupOptimization.GeneralDeltaIP.Binary
