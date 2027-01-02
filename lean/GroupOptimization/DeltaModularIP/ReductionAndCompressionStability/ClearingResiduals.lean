import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.ClearingDecomposition

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Clearing (C2). Restriction modulo the section is onto. The restriction
itself is the unique representative vanishing on the private basis.
The remaining coordinates read linear forms spanning the quotient dual. -/
theorem clearingResiduals [Fintype E] [Fintype C] (V : BinarySpace E)
    (D : C → Set E) (J : Set E) (h : Clearing V D J) (i : C) :
    let B := D i
    let P := proj V B
    let S := (sect V B).submoduleOf P
    let restrict := clearedRestriction V J B
    let π := S.mkQ.comp restrict
    Surjective π ∧
    (∀ (u : cleared V J) (x : P),
      (S.mkQ x = π u ∧ ∀ e : B, e.val ∈ J → x.val e = 0) ↔ x = restrict u) ∧
    ∃ residual : ↥(B \ J) → Dual (ZMod 2) (P ⧸ S),
      (∀ e u, residual e (π u) = u.val e.val) ∧
      Submodule.span (ZMod 2) (Set.range residual) = ⊤ := by
  intro B P S restrict π
  have sur : Surjective π := by
    intro z
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    obtain ⟨w, hw, eq⟩ := x.property
    have mem : w ∈ (⨆ i, cleared V (D i)ᶜ) ⊔ cleared V J := by
      rw [(clearingDecomposition V D J h).2.2.1]; exact hw
    obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp mem
    obtain ⟨v, hv, _, localEq⟩ := clearingDecomposition_aux_sum h hy
    refine ⟨⟨u, hu⟩, Eq.symm ?_⟩
    change S.mkQ x = S.mkQ (restrict ⟨u, hu⟩)
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    refine Binary.mem_sectionSpace.mpr ⟨_, (hv i).1, LinearMap.mem_ker.mp (hv i).2, ?_⟩
    funext e
    change v i e = x.val e - u e
    rw [← eq]
    change v i e = y e + u e - u e
    rw [add_sub_cancel_right, localEq i e e.property]
  have unique (u : cleared V J) (x : P) :
      (S.mkQ x = π u ∧ ∀ e : B, e.val ∈ J → x.val e = 0) ↔ x = restrict u := by
    have pin := (Shared.Wing.mem_center_iff.mp u.property).2
    refine ⟨fun hx ↦ ?_, by rintro rfl; exact ⟨rfl, fun e ↦ pin _⟩⟩
    have diff : x - restrict u ∈ S := (Submodule.Quotient.mk_eq_zero S).mp
      (by change S.mkQ (x - restrict u) = 0; rw [map_sub]; exact sub_eq_zero.mpr hx.1)
    obtain ⟨v, hv, off, eq⟩ := Binary.mem_sectionSpace.mp (show (x - restrict u).val ∈
      sect V B from diff)
    have zero : v = 0 := by
      refine (h.bases i 0).unique ⟨hv, ?_, ?_⟩ ⟨V.zero_mem, by simp, fun _ _ ↦ rfl⟩
      · exact fun e live ↦ by_contra fun out ↦ live (congrFun off ⟨e, out⟩)
      rintro e ⟨he, hj⟩
      exact (congrFun eq ⟨e, he⟩).trans (sub_eq_zero.mpr
        ((hx.2 ⟨e, he⟩ hj).trans (pin e hj).symm))
    apply sub_eq_zero.mp
    apply Subtype.ext
    rw [← eq, zero, map_zero]; rfl
  have pick (e : ↥(B \ J)) : ∃ g : Dual (ZMod 2) (P ⧸ S), ∀ u, g (π u) = u.val e.val := by
    apply triangleCells_aux_factor π (column (cleared V J) e)
    intro u hu
    have zero : (0 : P) = restrict u := (unique u 0).mp
      ⟨(map_zero _).trans (LinearMap.mem_ker.mp hu).symm, fun _ _ ↦ rfl⟩
    exact congrFun (congrArg Subtype.val zero.symm) ⟨e.val, e.property.1⟩
  choose residual eval using pick
  refine ⟨sur, unique, residual, eval, ?_⟩
  let W := Submodule.span (ZMod 2) (Set.range residual)
  have zero : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨u, rfl⟩ := sur z
    have all : restrict u = 0 := by
      apply Subtype.ext
      funext e
      by_cases hj : e.val ∈ J
      · exact (Shared.Wing.mem_center_iff.mp u.property).2 e hj
      let j : ↥(B \ J) := ⟨e.val, e.property, hj⟩
      exact (eval j u).symm.trans ((Submodule.mem_dualCoannihilator _).mp hz _
        (Submodule.subset_span (Set.mem_range_self j)))
    change S.mkQ (restrict u) = 0
    rw [all, map_zero]
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), zero,
    Submodule.dualAnnihilator_bot]

end GroupOptimization.DeltaModularIP.Reduction
end
