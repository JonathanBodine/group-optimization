import GroupOptimization.DeltaModularIP.Shared.Saturation.Basis
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Grouping the determinant by the rows used on the left

For a row set of the right cardinality we zero the left block outside
that set. Exactly the permutation terms assigned to the set remain.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Intersection.Laplace

open Matrix Finset Equiv

variable {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]

def leftRows (σ : Perm (A ⊕ B)) : Finset (A ⊕ B) :=
  univ.image (fun a : A => σ (.inl a))

theorem card_leftRows (σ : Perm (A ⊕ B)) :
    (leftRows σ).card = Fintype.card A := by
  rw [leftRows, card_image_of_injective, card_univ]
  exact σ.injective.comp Sum.inl_injective

theorem mem_leftRows (σ : Perm (A ⊕ B)) (a : A) : σ (.inl a) ∈ leftRows σ :=
  mem_image.mpr ⟨a, mem_univ _, rfl⟩

theorem notMem_leftRows (σ : Perm (A ⊕ B)) (b : B) : σ (.inr b) ∉ leftRows σ := by
  intro h
  obtain ⟨_, _, he⟩ := mem_image.mp h
  cases σ.injective he

variable (X : Matrix (A ⊕ B) A ℚ) (Y : Matrix (A ⊕ B) B ℚ)

def restrictLeft (s : Finset (A ⊕ B)) : Matrix (A ⊕ B) (A ⊕ B) ℚ :=
  fromCols (of fun i j => if i ∈ s then X i j else 0) Y

variable [Fintype B]

theorem det_restrictLeft (s : Finset (A ⊕ B)) (hs : s.card = Fintype.card A) :
    (restrictLeft X Y s).det =
      ∑ σ : Perm (A ⊕ B) with leftRows σ = s,
        Perm.sign σ • ∏ i, fromCols X Y (σ i) i := by
  rw [det_apply, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · subst s
    congr 1
    refine prod_congr rfl fun i _ => ?_
    cases i with
    | inl a => simp [restrictLeft, mem_leftRows]
    | inr b => rfl
  · have hex : ∃ a : A, σ (.inl a) ∉ s := by
      by_contra! hsub
      apply h
      refine eq_of_subset_of_card_le ?_ (by rw [hs, card_leftRows])
      intro i hi
      obtain ⟨a, _, rfl⟩ := mem_image.mp hi
      exact hsub a
    obtain ⟨a, ha⟩ := hex
    rw [prod_eq_zero (mem_univ (.inl a)) (by simp [restrictLeft, ha]), smul_zero]

theorem det_fromCols_eq_sum :
    (fromCols X Y).det =
      ∑ s ∈ powersetCard (Fintype.card A) (univ : Finset (A ⊕ B)),
        (restrictLeft X Y s).det := by
  let t := powersetCard (Fintype.card A) (univ : Finset (A ⊕ B))
  have hm : ∀ σ ∈ univ, leftRows σ ∈ t := fun σ _ =>
    mem_powersetCard.mpr ⟨subset_univ _, card_leftRows σ⟩
  rw [det_apply, ← sum_fiberwise_of_maps_to hm]
  exact sum_congr rfl fun s hs => (det_restrictLeft X Y s (mem_powersetCard.mp hs).2).symm

end GroupOptimization.DeltaModularIP.Shared.Intersection.Laplace

/-! # Bounding the two-block Laplace expansion

A permutation contributing to a row set puts its restricted matrix
in block triangular form. The permutation sign disappears under absolute
value, leaving the product of two maximal minor magnitudes.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Intersection

open Matrix Finset Equiv

namespace Laplace

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (X : Matrix (A ⊕ B) A ℚ) (Y : Matrix (A ⊕ B) B ℚ)

theorem abs_det_leftRows (σ : Perm (A ⊕ B)) :
    |(restrictLeft X Y (leftRows σ)).det| =
      |(X.submatrix (σ ∘ Sum.inl) id).det| * |(Y.submatrix (σ ∘ Sum.inr) id).det| := by
  have block : (restrictLeft X Y (leftRows σ)).submatrix σ id =
      fromBlocks (X.submatrix (σ ∘ Sum.inl) id) (Y.submatrix (σ ∘ Sum.inl) id)
        0 (Y.submatrix (σ ∘ Sum.inr) id) := by
    ext (i | i) (j | j) <;> simp [restrictLeft, mem_leftRows, notMem_leftRows]
  have h := congrArg abs (det_permute σ (restrictLeft X Y (leftRows σ)))
  rw [block, det_fromBlocks_zero₂₁, abs_mul] at h
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simpa [hs] using h.symm

theorem abs_det_restrictLeft_le (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : ∀ e : A → A ⊕ B, |(X.submatrix e id).det| ≤ x)
    (hY : ∀ e : B → A ⊕ B, |(Y.submatrix e id).det| ≤ y)
    (s : Finset (A ⊕ B)) (hs : s.card = Fintype.card A) :
    |(restrictLeft X Y s).det| ≤ x * y := by
  by_cases h : ∃ σ, leftRows σ = s
  · obtain ⟨σ, rfl⟩ := h
    rw [abs_det_leftRows]
    exact mul_le_mul (hX _) (hY _) (abs_nonneg _) hx
  · rw [det_restrictLeft X Y s hs, sum_eq_zero, abs_zero]
    · exact mul_nonneg hx hy
    · intro σ hσ
      exact (h ⟨σ, (mem_filter.mp hσ).2⟩).elim

end Laplace

open Laplace

theorem laplace :
    ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (X : Matrix (A ⊕ B) A ℚ) (Y : Matrix (A ⊕ B) B ℚ) (x y : ℚ),
      0 ≤ x → 0 ≤ y →
      (∀ e : A → A ⊕ B, |(X.submatrix e id).det| ≤ x) →
      (∀ e : B → A ⊕ B, |(Y.submatrix e id).det| ≤ y) →
      |(fromCols X Y).det| ≤
        (Nat.choose (Fintype.card A + Fintype.card B) (Fintype.card A) : ℚ) * x * y := by
  intro A B _ _ _ _ X Y x y hx hy hX hY
  rw [det_fromCols_eq_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun s hs =>
    abs_det_restrictLeft_le X Y x y hx hy hX hY s (mem_powersetCard.mp hs).2).trans ?_
  rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_sum, mul_assoc]

end GroupOptimization.DeltaModularIP.Shared.Intersection

/-! # Extending a prescribed lattice basis

The smaller lattice is saturated in the larger. The quotient is a
finitely generated torsion-free abelian group and hence free. Splitting
the quotient map adjoins a basis of this quotient.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Intersection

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

end GroupOptimization.DeltaModularIP.Shared.Intersection

/-! # Eliminating a shared row block

Eliminating the rows of `Z` on columns `I` commutes with stacking the
remaining rows. A maximal minor bound on a stack therefore controls
the minors of the residual, divided by the pivot magnitude.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Intersection.JointBound

open Matrix

variable {K A B C E : Type} [Fintype K] [DecidableEq K]
  (Z : Matrix K E ℚ) (X : Matrix A E ℚ) (Y : Matrix B E ℚ) (I : K → E)

def residual (J : C → E) : Matrix A C ℚ :=
  X.submatrix id J - X.submatrix id I * (Z.submatrix id I)⁻¹ * Z.submatrix id J

theorem residual_fromRows (J : C → E) :
    residual Z (fromRows X Y) I J =
      fromRows (residual Z X I J) (residual Z Y I J) := by
  ext (i | i) j <;> rfl

variable [Fintype A] [DecidableEq A]

theorem det_shared (J : A → E) (hZ : (Z.submatrix id I).det ≠ 0) :
    ((fromRows Z X).submatrix id (Sum.elim I J)).det =
      (Z.submatrix id I).det * (residual Z X I J).det := by
  have block : (fromRows Z X).submatrix id (Sum.elim I J) =
      fromBlocks (Z.submatrix id I) (Z.submatrix id J)
        (X.submatrix id I) (X.submatrix id J) := by
    ext (i | i) (j | j) <;> rfl
  let _ : Invertible (Z.submatrix id I) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hZ)
  rw [block, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  rfl

theorem residual_bound (J : C → E) {x : ℚ} (hZ : (Z.submatrix id I).det ≠ 0)
    (hX : ∀ e : K ⊕ A → E, |((fromRows Z X).submatrix id e).det| ≤ x)
    (e : A → C) :
    |((residual Z X I J)ᵀ.submatrix e id).det| ≤ x / |(Z.submatrix id I).det| := by
  have h := hX (Sum.elim I (J ∘ e))
  rw [det_shared Z X I _ hZ, abs_mul] at h
  change |(residual Z X I (J ∘ e))ᵀ.det| ≤ _
  rw [det_transpose, le_div_iff₀ (abs_pos.mpr hZ), mul_comm]
  exact h

end GroupOptimization.DeltaModularIP.Shared.Intersection.JointBound

end

/-! # A product bound for two matrices with shared rows

This is the determinant estimate. The same
pivot occurs twice in the Laplace bound on the residuals. One copy
restores the determinant of the full stack, leaving the other as the
factor measuring the shared rows.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Intersection

open Matrix JointBound

theorem shared_bound {K A B E : Type} [Fintype K] [Fintype A] [Fintype B]
    [DecidableEq K] [DecidableEq A] [DecidableEq B]
    (Z : Matrix K E ℚ) (X : Matrix A E ℚ) (Y : Matrix B E ℚ)
    (I : K → E) (J : A ⊕ B → E) (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hZ : (Z.submatrix id I).det ≠ 0)
    (hX : ∀ e : K ⊕ A → E, |((fromRows Z X).submatrix id e).det| ≤ x)
    (hY : ∀ e : K ⊕ B → E, |((fromRows Z Y).submatrix id e).det| ≤ y) :
    |(Z.submatrix id I).det| *
        |((fromRows Z (fromRows X Y)).submatrix id (Sum.elim I J)).det| ≤
      (Nat.choose (Fintype.card A + Fintype.card B) (Fintype.card A) : ℚ) * x * y := by
  have hd := abs_pos.mpr hZ
  have h := laplace (residual Z X I J)ᵀ (residual Z Y I J)ᵀ
    (x / |(Z.submatrix id I).det|) (y / |(Z.submatrix id I).det|)
    (div_nonneg hx hd.le) (div_nonneg hy hd.le)
    (residual_bound Z X I J hZ hX) (residual_bound Z Y I J hZ hY)
  rw [← transpose_fromRows, det_transpose, ← mul_div_assoc _ x _, div_mul_div_comm,
    le_div_iff₀ (mul_pos hd hd)] at h
  rw [det_shared Z _ I J hZ, residual_fromRows, abs_mul, ← mul_assoc, mul_comm]
  exact h

end GroupOptimization.DeltaModularIP.Shared.Intersection

/-! # Extending the basis of the intersection in both spaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Intersection

open Matrix Module Saturation Submodule Cap

variable {ι J K A B : Type} {L X Y : Submodule ℚ (ι → ℚ)}

/-- Rational rows of an arbitrary integral lattice basis. -/
def display (b : Basis J ℤ (integralPoints L)) : Matrix J ι ℚ :=
  Matrix.of fun i j ↦ ((b i).val j : ℚ)

theorem display_span [Fintype ι] (b : Basis J ℤ (integralPoints L)) :
    span ℚ (Set.range (display b).row) = L := by
  have he : (display b).row = L.subtype ∘ rationalBasis b := by
    funext i
    rw [Function.comp_apply,rationalBasis_apply]
    rfl
  rw [he,Set.range_comp,← map_span,Basis.span_eq,map_subtype_top]

def tail (b : Basis (K ⊕ A) ℤ (integralPoints X)) : Matrix A ι ℚ :=
  (display b).submatrix Sum.inr id

theorem decompose (z : Basis K ℤ (integralPoints L)) (x : Basis (K ⊕ A) ℤ (integralPoints X))
    (hx : ∀ i, (x (.inl i)).val = (z i).val) :
    fromRows (display z) (tail x) = display x := by
  ext (i | j) a
  · simp [display,hx]
  · rfl

theorem rows_union (Z : Matrix K ι ℚ) (P : Matrix A ι ℚ) :
    Set.range (fromRows Z P).row = Set.range Z.row ∪ Set.range P.row := by
  ext v
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr j,rfl⟩

theorem independent_joint [Fintype ι] [Fintype K] [Fintype A] [Fintype B]
    (z : Basis K ℤ (integralPoints (X ⊓ Y))) (x : Basis (K ⊕ A) ℤ (integralPoints X))
    (y : Basis (K ⊕ B) ℤ (integralPoints Y))
    (hx : ∀ i, (x (.inl i)).val = (z i).val) (hy : ∀ i, (y (.inl i)).val = (z i).val) :
    LinearIndependent ℚ (fromRows (display z) (fromRows (tail x) (tail y))).row := by
  have h : span ℚ (Set.range (fromRows (display z) (fromRows (tail x) (tail y))).row) = X ⊔ Y := by
    have hu : Set.range (fromRows (display z) (fromRows (tail x) (tail y))).row =
        Set.range (display x).row ∪ Set.range (display y).row := by
      rw [← decompose z x hx,← decompose z y hy]
      simp only [rows_union]
      exact Set.union_union_distrib_left ..
    rw [hu,span_union,display_span,display_span]
  rw [linearIndependent_iff_card_eq_finrank_span]
  change _ = finrank ℚ ↥(span ℚ _)
  rw [h]
  have hi := finrank_sup_add_finrank_inf_eq X Y
  rw [finrank_eq_card_basis (rationalBasis x),finrank_eq_card_basis (rationalBasis y),
      finrank_eq_card_basis (rationalBasis z)] at hi
  simp only [Fintype.card_sum] at hi ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.Intersection

end

/-! # Extending a chosen pivot

For the intersection estimate, keep the
chosen columns on the common rows. Eliminate their entries from the
additional rows and select a full minor of the resulting residual.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Intersection

open Matrix GroupConstrainedIP.MinorBounds

variable {K A E : Type} [Fintype K] [Fintype A]

private theorem independent_residual (Z : Matrix K E ℚ) (X : Matrix A E ℚ)
    (L : Matrix A K ℚ) (h : LinearIndependent ℚ (fromRows Z X).row) :
    LinearIndependent ℚ (X - L * Z).row := by
  have he (v : A → ℚ) : Sum.elim (-(v ᵥ* L)) v ᵥ* fromRows Z X = v ᵥ* (X - L * Z) := by
    rw [vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_vecMul, vecMul_vecMul,
      vecMul_sub, sub_eq_add_neg, add_comm]
  apply vecMul_injective_iff.mp
  intro u v huv
  have h' := vecMul_injective_iff.mpr h ((he u).trans (huv.trans (he v).symm))
  exact funext fun i ↦ congrFun h' (Sum.inr i)

theorem extend_pivot [Fintype E] [DecidableEq K] [DecidableEq A]
    (Z : Matrix K E ℚ) (X : Matrix A E ℚ) (I : K → E)
    (hz : (Z.submatrix id I).det ≠ 0) (h : LinearIndependent ℚ (fromRows Z X).row) :
    ∃ J : A → E, ((fromRows Z X).submatrix id (Sum.elim I J)).det ≠ 0 := by
  let P := Z.submatrix id I
  let L := X.submatrix id I * P⁻¹
  let Y := X - L * Z
  have hy : LinearIndependent ℚ Yᵀ.col := independent_residual Z X L h
  obtain ⟨J, hj⟩ := (independent_iff_square Yᵀ).mp hy
  rw [← transpose_submatrix, det_transpose] at hj
  have he : (fromRows Z X).submatrix id (Sum.elim I J) =
      fromBlocks P (Z.submatrix id J) (X.submatrix id I) (X.submatrix id J) := by
    ext (i | i) (j | j) <;> rfl
  let _ : Invertible P := invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hz)
  refine ⟨J, ?_⟩
  rw [he, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact mul_ne_zero hz hj

end GroupOptimization.DeltaModularIP.Shared.Intersection
