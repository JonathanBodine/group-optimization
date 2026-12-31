import GeneralDeltaChallenges.Nested
import GeneralDeltaIP.Saturation.Basis
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Extending a prescribed lattice basis

The smaller lattice is saturated in the larger. The quotient is a
finitely generated torsion-free abelian group and hence free. Splitting
the quotient map adjoins a basis of this quotient.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Module Saturation Submodule

private theorem split_basis {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N]
    (f : M →ₗ[ℤ] N) (hf : Function.Injective f)
    (hs : ∀ (n : ℤ), n ≠ 0 → ∀ z, n • z ∈ LinearMap.range f → z ∈ LinearMap.range f)
    {k : ℕ} (b : Basis (Fin k) ℤ M) :
    ∃ (a : ℕ) (B : Basis (Fin k ⊕ Fin a) ℤ N), ∀ i, B (.inl i) = f (b i) := by
  let P := LinearMap.range f
  let _ : IsTorsionFree ℤ (N ⧸ P) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro n z hz
    obtain ⟨x, rfl⟩ := P.mkQ_surjective z
    rw [← P.mkQ.map_smul, mkQ_apply, Quotient.mk_eq_zero] at hz
    rw [mkQ_apply, Quotient.mk_eq_zero]
    exact or_iff_not_imp_left.mpr fun hn => hs n hn x hz
  obtain ⟨g, hg⟩ := P.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.mkQ_surjective)
  have hg' (z : N ⧸ P) : P.mkQ (g z) = z := LinearMap.congr_fun hg z
  have hf' (x : M) : P.mkQ (f x) = 0 := (Quotient.mk_eq_zero P).mpr ⟨x, rfl⟩
  have hb : Function.Bijective (f.coprod g) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ hxy
      change f x + g y = 0 at hxy
      have hy := congrArg P.mkQ hxy
      rw [map_add, hf', hg', zero_add, map_zero] at hy
      subst y
      rw [map_zero, add_zero] at hxy
      exact Prod.ext (hf (hxy.trans (map_zero f).symm)) rfl
    · intro y
      have h : y - g (P.mkQ y) ∈ P := by
        rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, hg', sub_self]
      obtain ⟨x, hx⟩ := h
      exact ⟨(x, P.mkQ y), (congrArg (· + g (P.mkQ y)) hx).trans (sub_add_cancel _ _)⟩
  let B := b.prod (finBasis ℤ (N ⧸ P))
  refine ⟨_, B.map (LinearEquiv.ofBijective (f.coprod g) hb), ?_⟩
  intro i
  rw [Basis.map_apply, LinearEquiv.ofBijective_apply, LinearMap.coprod_apply]
  simp [B, Basis.prod_apply]

theorem extend {ι : Type} [Fintype ι] {L X : Submodule ℚ (ι → ℚ)} {k : ℕ}
    (h : L ≤ X) (b : Basis (Fin k) ℤ (integralPoints L)) :
    ∃ a : ℕ, k + a = finrank ℚ X ∧ ∃ B : Basis (Fin k ⊕ Fin a) ℤ (integralPoints X),
      ∀ i, (B (.inl i) : ι → ℤ) = (b i : ι → ℤ) := by
  have hi : integralPoints L ≤ integralPoints X := fun _ hx => h hx
  have hs (n : ℤ) (hn : n ≠ 0) (z : integralPoints X)
      (hz : n • z ∈ LinearMap.range (inclusion hi)) : z ∈ LinearMap.range (inclusion hi) := by
    obtain ⟨u, hu⟩ := hz
    have he : u.val = n • z.val := congrArg Subtype.val hu
    have hm : n • z.val ∈ integralPoints L := he ▸ u.property
    exact ⟨⟨z.val, (smul_mem_integralPoints_iff hn).mp hm⟩, rfl⟩
  obtain ⟨a, B, hB⟩ := split_basis _ (inclusion_injective hi) hs b
  refine ⟨a, ?_, B, fun i => congrArg Subtype.val (hB i)⟩
  rw [← finrank_integralPoints, finrank_eq_card_basis B, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

end GroupOptimization.GeneralDeltaIP.Intersection
