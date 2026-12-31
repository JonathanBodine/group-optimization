import GeneralDeltaChallenges.Grid
import GeneralDeltaIP.Binary.CutOrder

/-! # Testing a cut by independent linear forms -/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module

/-- The forms vanish on the section and can be set independently on
the projection, as witnessed by one word per coordinate vector. -/
theorem card_le_cutOrder_of_forms {K E I : Type} [Field K] [Fintype E] [Fintype I]
    [DecidableEq I] (U : Submodule K (E → K)) (S : Set E)
    (z : I → (S → K) →ₗ[K] K)
    (h₀ : ∀ x ∈ sectionSpace U S, ∀ i, z i x = 0)
    (h₁ : ∀ i, ∃ x ∈ U, ∀ j, z j (restrictCoords K S x) = if i = j then 1 else 0) :
    Nat.card I ≤ cutOrder U S := by
  let f := LinearMap.pi z
  have hs : (project U S).map f = ⊤ := by
    choose x hx he using h₁
    apply top_unique
    intro b _
    refine ⟨_,mem_project.mpr ⟨_,U.sum_mem
      (fun i (_ : i ∈ Finset.univ) ↦ U.smul_mem (b i) (hx i)),rfl⟩,?_⟩
    funext j
    change z j (restrictCoords K S (∑ i, b i • x i)) = b j
    simp [map_sum,map_smul,he]
  have hk : sectionSpace U S ≤ project U S ⊓ LinearMap.ker f := by
    refine le_inf (sectionSpace_le_project _ _) (fun x hx ↦ LinearMap.mem_ker.mpr ?_)
    exact funext (h₀ x hx)
  have h := finrank_map_add_finrank_inf_ker (project U S) f
  rw [hs,finrank_top,finrank_pi] at h
  have := Submodule.finrank_mono hk
  have := cutOrder_add_finrank_sectionSpace U S
  rw [Nat.card_eq_fintype_card]
  omega

end GroupOptimization.GeneralDeltaIP.Binary
