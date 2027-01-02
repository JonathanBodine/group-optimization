import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.ClearingDecompositionHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Clearing (C1). The private rows of Dᵢ span the words supported on Dᵢ.
Their sum is direct and complementary in V to V₀. Dropping the pins identifies
V₀ with the center by restriction and gives the center dimension. -/
theorem clearingDecomposition [Fintype E] [Fintype C] (V : BinarySpace E)
    (D : C → Set E) (J : Set E) (h : Clearing V D J) :
    let rows := fun i ↦ cleared V (D i)ᶜ
    let V₀ := cleared V J
    iSupIndep rows ∧ Disjoint (⨆ i, rows i) V₀ ∧ (⨆ i, rows i) ⊔ V₀ = V ∧
    (∃ f : V₀ ≃ₗ[ZMod 2] sect V Jᶜ, ∀ (u : V₀) (e : ↥(Jᶜ)), (f u).val e = u.val e.val) ∧
    finrank (ZMod 2) (sect V Jᶜ) =
      finrank (ZMod 2) V - ∑ i, finrank (ZMod 2) (sect V (D i)) := by
  intro rows V₀
  have ind : iSupIndep rows := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s x hx sum i hi
    funext e
    by_cases he : e ∈ D i
    · exact (clearingDecomposition_aux_eval h s x hx i hi e he).symm.trans (congrFun sum e)
    exact (Shared.Wing.mem_center_iff.mp (hx i hi)).2 _ he
  have apart : Disjoint (⨆ i, rows i) V₀ := by
    apply Submodule.disjoint_def.mpr
    intro x hx zero
    obtain ⟨y, hy, sum, eq⟩ := clearingDecomposition_aux_sum h hx
    rw [← sum]
    refine Finset.sum_eq_zero fun i _ ↦ (h.bases i 0).unique ?_ ⟨V.zero_mem, by simp, fun _ _ ↦ rfl⟩
    obtain ⟨mem, sub⟩ := Pair.mem_onSet.mp (hy i)
    exact ⟨mem, sub, fun e he ↦ (eq i e he.1).symm.trans
      ((Shared.Wing.mem_center_iff.mp zero).2 e he.2)⟩
  have total : (⨆ i, rows i) ⊔ V₀ = V := by
    refine le_antisymm (sup_le (iSup_le fun _ ↦ inf_le_left) inf_le_left) ?_
    intro x hx
    choose y hy using fun i ↦ (h.bases i x).exists
    have mem (i) : y i ∈ rows i := Pair.mem_onSet.mpr ⟨(hy i).1, (hy i).2.1⟩
    refine Submodule.mem_sup.mpr ⟨∑ i, y i, Submodule.sum_mem _ (fun i _ ↦
      (le_iSup rows i) (mem i)), x - ∑ i, y i, Shared.Wing.mem_center_iff.mpr
      ⟨V.sub_mem hx (V.sum_mem fun i _ ↦ (hy i).1), ?_⟩, add_sub_cancel ..⟩
    intro e he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.covered he)
    exact sub_eq_zero.mpr ((clearingDecomposition_aux_eval h Finset.univ y
      (fun j _ ↦ mem j) i (Finset.mem_univ _) e hi).trans ((hy i).2.2 e ⟨hi, he⟩)).symm
  have section_eq : sect V Jᶜ = proj V₀ Jᶜ := by rw [sect, compl_compl]; rfl
  let g := (read (ZMod 2) (Subtype.val : ↥(Jᶜ) → E)).comp V₀.subtype
  have toSect (x : V₀) : g x ∈ sect V Jᶜ := section_eq.symm ▸
    (show g x ∈ proj V₀ Jᶜ from ⟨_, x.property, rfl⟩)
  have bij : Bijective (g.codRestrict _ toSect) := by
    constructor
    · intro x y eq
      apply Subtype.ext
      funext e
      by_cases he : e ∈ J
      · exact ((Shared.Wing.mem_center_iff.mp x.property).2 e he).trans
          ((Shared.Wing.mem_center_iff.mp y.property).2 e he).symm
      exact congrFun (congrArg Subtype.val eq) ⟨e, he⟩
    rintro ⟨x, hx⟩
    rw [section_eq] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨⟨u, hu⟩, rfl⟩
  let e := LinearEquiv.ofBijective _ bij
  refine ⟨ind, apart, total, ⟨e, fun _ _ ↦ rfl⟩, ?_⟩
  let l : (∀ i, rows i) →ₗ[ZMod 2] (E → ZMod 2) :=
    ∑ i, (rows i).subtype.comp (LinearMap.proj i)
  have eval (x) : l x = ∑ i, (x i).val := by simp [l, LinearMap.sum_apply]
  have inj : Injective l := by
    intro x y eq
    rw [eval, eval] at eq
    have z := (iSupIndep_iff_finsetSum_eq_imp_eq rows).mp ind Finset.univ
      (fun i ↦ (x i).val) (fun i ↦ (y i).val) (fun i _ ↦ ⟨(x i).property, (y i).property⟩) eq
    exact funext fun i ↦ Subtype.ext (z i (Finset.mem_univ _))
  have ran : LinearMap.range l = ⨆ i, rows i := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [eval]
      exact Submodule.sum_mem _ fun i _ ↦ (le_iSup rows i) (x i).property
    intro x hx
    obtain ⟨y, hy, sum, _⟩ := clearingDecomposition_aux_sum h hx
    exact ⟨fun i ↦ ⟨y i, hy i⟩, (eval _).trans sum⟩
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i, rows i) V₀
  rw [total, disjoint_iff.mp apart, finrank_bot, add_zero, ← ran,
    LinearMap.finrank_range_of_inj inj, Module.finrank_pi_fintype, e.finrank_eq] at dim
  have same (i) : finrank (ZMod 2) (sect V (D i)) = finrank (ZMod 2) (rows i) :=
    Binary.finrank_sectionSpace_eq_finrank_inf_ker V (D i)
  simp_rw [same]
  rw [dim, Nat.add_sub_cancel_left]

end GroupOptimization.DeltaModularIP.Reduction
end
