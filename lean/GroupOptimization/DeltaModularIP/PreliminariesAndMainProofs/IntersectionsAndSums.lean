import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ProjectionsSectionsAndReductionHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

omit [Fintype E] in
private theorem intersectionsAndSums_aux_order {J H : Type} [Fintype J] [Fintype H]
    [DecidableEq J] [DecidableEq H] (Z : Matrix J E ℚ) (Y : Matrix H E ℚ)
    (e : J ⊕ H → E) (he : ((Z.fromRows Y).submatrix id e).det ≠ 0) :
    ∃ (I : J → E) (T : H → E), (Z.submatrix id I).det ≠ 0 ∧
      |((Z.fromRows Y).submatrix id (Sum.elim I T)).det| =
        |((Z.fromRows Y).submatrix id e).det| := by
  have hi : LinearIndependent ℚ (Z.submatrix id e).row :=
    (linearIndependent_rows_of_det_ne_zero he).comp Sum.inl Sum.inl_injective
  obtain ⟨f, hf⟩ :=
    (GroupConstrainedIP.MinorBounds.independent_iff_square (Z.submatrix id e)ᵀ).mp hi
  rw [← transpose_submatrix, det_transpose] at hf
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hn
    exact hf (det_zero_of_column_eq hn (by intro k; simp [h]))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inl f Sum.inl_injective hinj
  refine ⟨e ∘ f, e ∘ σ ∘ Sum.inr, hf, ?_⟩
  have eq : Sum.elim (e ∘ f) (e ∘ σ ∘ Sum.inr) = e ∘ σ := by
    funext i
    cases i <;> simp [hσ]
  rw [eq]
  exact abs_det_submatrix_equiv_equiv (Equiv.refl _) σ ((Z.fromRows Y).submatrix id e)

open Intersection Saturation in
private theorem intersectionsAndSums_aux_joint {J A B : Type} [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq J] [DecidableEq A] [DecidableEq B]
    (L U : RationalSpace E) (z : Basis J ℤ (integralPoints (L ⊓ U)))
    (x : Basis (J ⊕ A) ℤ (integralPoints L)) (y : Basis (J ⊕ B) ℤ (integralPoints U))
    (hx : ∀ i, (x (.inl i)).val = (z i).val) (hy : ∀ i, (y (.inl i)).val = (z i).val) :
    let M := fromRows (display z) (fromRows (tail x) (tail y))
    0 < sumIndex L U ∧
    (∀ e, (M.submatrix id e).det ≠ 0 → (sumIndex L U : ℚ) ≤ |(M.submatrix id e).det|) ∧
    ∃ e, |(M.submatrix id e).det| = ((sumIndex L U * μ (L ⊔ U) : ℕ) : ℚ) := by
  intro M
  let P : Matrix (J ⊕ A ⊕ B) E ℤ := Matrix.of (Sum.elim (fun i ↦ (z i).val)
    (Sum.elim (fun i ↦ (x (.inr i)).val) (fun i ↦ (y (.inr i)).val)))
  have he : overQ P = M := by ext (i | i | i) j <;> rfl
  have hspan : Submodule.span ℤ (Set.range P.row) = lattice L ⊔ lattice U := by
    have h : Set.range P.row = Set.range ((integralPoints L).subtype ∘ x) ∪
        Set.range ((integralPoints U).subtype ∘ y) := by
      ext v
      constructor
      · rintro ⟨i | i | i, rfl⟩
        · exact Or.inl ⟨.inl i, hx i⟩
        · exact Or.inl ⟨.inr i, rfl⟩
        · exact Or.inr ⟨.inr i, rfl⟩
      · rintro (⟨i | i, rfl⟩ | ⟨i | i, rfl⟩)
        · exact ⟨.inl i, (hx i).symm⟩
        · exact ⟨.inr (.inl i), rfl⟩
        · exact ⟨.inl i, (hy i).symm⟩
        · exact ⟨.inr (.inr i), rfl⟩
    rw [h, Submodule.span_union, Set.range_comp, Set.range_comp, ← Submodule.map_span,
      ← Submodule.map_span, Basis.span_eq, Basis.span_eq, Submodule.map_subtype_top,
      Submodule.map_subtype_top]
    rfl
  have hd : Fintype.card (J ⊕ A ⊕ B) = finrank ℚ ↥(L ⊔ U) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L U
    rw [finrank_eq_card_basis (rationalBasis x), finrank_eq_card_basis (rationalBasis y),
      finrank_eq_card_basis (rationalBasis z)] at h
    simp only [Fintype.card_sum] at h ⊢
    omega
  have hle : lattice L ⊔ lattice U ≤ lattice (L ⊔ U) :=
    sup_le (fun _ h ↦ (show L ≤ L ⊔ U from le_sup_left) h)
      (fun _ h ↦ (show U ≤ L ⊔ U from le_sup_right) h)
  have h := intersectionsAndSums_aux_index (L ⊔ U) _ hle P hspan
    (by rw [he]; exact independent_joint z x y hx hy) hd
  rw [he] at h
  exact h

open Intersection Saturation Cap in
private theorem intersectionsAndSums_aux_bound {J A B : Type} [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq J] [DecidableEq A] [DecidableEq B]
    (L U : RationalSpace E) (z : Basis J ℤ (integralPoints (L ⊓ U)))
    (x : Basis (J ⊕ A) ℤ (integralPoints L)) (y : Basis (J ⊕ B) ℤ (integralPoints U))
    (hx : ∀ i, (x (.inl i)).val = (z i).val) (hy : ∀ i, (y (.inl i)).val = (z i).val) :
    0 < sumIndex L U ∧ sumIndex L U * max (μ (L ⊓ U)) (μ (L ⊔ U)) ≤
      (Fintype.card A + Fintype.card B).choose (Fintype.card A) * μ L * μ U := by
  let M := fromRows (display z) (fromRows (tail x) (tail y))
  obtain ⟨hp, hlo, e, he⟩ := intersectionsAndSums_aux_joint L U z x y hx hy
  have upper (I : J → E) (T : A ⊕ B → E) (hi : ((display z).submatrix id I).det ≠ 0) :
      |((display z).submatrix id I).det| * |(M.submatrix id (Sum.elim I T)).det| ≤
      ((Fintype.card A + Fintype.card B).choose (Fintype.card A) : ℚ) * μ L * μ U :=
    shared_bound (display z) (tail x) (tail y) I T (rho L) (rho U)
      (by positivity) (by positivity) hi
      (by rw [decompose z x hx]; exact display_bound x)
      (by rw [decompose z y hy]; exact display_bound y)
  refine ⟨hp, ?_⟩
  rw [mul_max_of_nonneg _ _ hp.le]
  apply max_le
  · obtain ⟨I, hI⟩ := attains z
    have h : |((display z).submatrix id I).det| = (μ (L ⊓ U) : ℚ) := by
      rw [display_det, hI]
      rfl
    have hz : ((display z).submatrix id I).det ≠ 0 := by
      apply abs_pos.mp
      rw [h, μ_eq_rho]
      exact_mod_cast rho_pos _
    obtain ⟨T, hT⟩ := extend_pivot _ _ I hz (independent_joint z x y hx hy)
    have hb := (mul_le_mul_of_nonneg_left (hlo _ hT) (abs_nonneg _)).trans (upper I T hz)
    rw [h, mul_comm (μ (L ⊓ U) : ℚ)] at hb
    exact_mod_cast hb
  · have hn : (M.submatrix id e).det ≠ 0 := by
      apply abs_pos.mp
      rw [show |(M.submatrix id e).det| = _ from he, μ_eq_rho]
      exact_mod_cast Nat.mul_pos hp (rho_pos _)
    obtain ⟨I, T, hi, ht⟩ :=
      intersectionsAndSums_aux_order (display z) (fromRows (tail x) (tail y)) e hn
    have hu : 1 ≤ |((display z).submatrix id I).det| := by
      have h := abs_pos.mpr hi
      rw [display_det] at h ⊢
      norm_cast at h ⊢
    have hb := (le_mul_of_one_le_left (abs_nonneg _) hu).trans (upper I T hi)
    unfold M at hb
    rw [ht, he] at hb
    exact_mod_cast hb

/-- Lemma 2.6 (Intersections and sums). The sum of the two lattices has finite
index in the lattice of the sum. This index times either maximal-minor ratio is
bounded by the binomial factor times the product of the original ratios.
A subgroup index of zero would denote infinite index. -/
theorem intersectionsAndSums (L U : RationalSpace E) :
    let a := finrank ℚ L - finrank ℚ ↥(L ⊓ U)
    let b := finrank ℚ U - finrank ℚ ↥(L ⊓ U)
    0 < sumIndex L U ∧
    sumIndex L U * max (μ (L ⊓ U)) (μ (L ⊔ U)) ≤ Nat.choose (a + b) a * μ L * μ U := by
  intro a b
  let z := finBasis ℤ (Saturation.integralPoints (L ⊓ U))
  obtain ⟨p, hp, x, hx⟩ := Intersection.extend inf_le_left z
  obtain ⟨q, hq, y, hy⟩ := Intersection.extend inf_le_right z
  rw [Saturation.finrank_integralPoints] at hp hq
  have h := intersectionsAndSums_aux_bound L U z x y hx hy
  simp only [Fintype.card_fin] at h
  rw [show a = p by unfold a; omega, show b = q by unfold b; omega]
  exact h

end GroupOptimization.DeltaModularIP
end
