import GeneralDeltaIP.AstraRegular.Residue
import GeneralDeltaIP.Cap.Presentation
import GeneralDeltaIP.Triangular.Index

/-! # Successive lattice indices for arbitrary primes

The argument generalizes Triangular.Index and Triangular.Divisibility.
It works over the integers without a Smith normal form. -/

set_option autoImplicit false
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Link
open Matrix Submodule Module

section Chain
variable {p : ℕ} [Fact p.Prime] {ι : Type} {r k : ℕ} {A : Matrix (Fin r) ι ℤ} {L : Submodule ℚ (ι → ℚ)}

theorem initialSupport_mono (x : Fin k → ι → ZMod p) : Monotone (initialSupport x) := by
  rintro _ _ h e ⟨i, hi, he⟩
  exact ⟨i, hi.trans_le h, he⟩

private theorem extend_along_chain {V : Type} [AddCommGroup V] [Module ℚ V]
    (v : ι → V) (S : ℕ → Set ι) (hs : Monotone S) (n : ℕ) :
    ∃ B ⊆ S n, LinearIndepOn ℚ v B ∧ ∀ j < n,
      v '' S (j + 1) ⊆ span ℚ (v '' (B ∩ S (j + 1))) := by
  induction n with
  | zero => exact ⟨∅, Set.empty_subset _, linearIndepOn_empty ℚ v, by simp⟩
  | succ n ih =>
    obtain ⟨B, hb, hi, hc⟩ := ih
    obtain ⟨C, hC, hbc, hsp, hli⟩ :=
      exists_linearIndepOn_extension hi (hb.trans (hs (Nat.le_succ n)))
    refine ⟨C, hC, hli, ?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact (hc j h).trans (span_mono (Set.image_mono (Set.inter_subset_inter_left _ hbc)))
    · rwa [Set.inter_eq_left.mpr hC]

/-- An adapted basis exists for every finite sequence of words, including
the empty sequence and the rank-zero case. -/
theorem exists_adapted [Fintype ι] (h : Cap.Presents A L) (x : Fin k → ι → ZMod p) :
    ∃ I, Adapted A x I := by
  classical
  let M := A.map (Int.castRingHom ℚ)
  obtain ⟨B, _, hb, hc⟩ :=
    extend_along_chain M.col (initialSupport x) (initialSupport_mono x) k
  obtain ⟨C, _, hbc, hsp, hi⟩ := exists_linearIndepOn_extension hb (Set.subset_univ _)
  rw [Set.image_univ] at hsp
  have he : span ℚ (Set.range (M.col ∘ (Subtype.val : C → ι))) =
      span ℚ (Set.range M.col) := by
    rw [Set.range_comp, Subtype.range_coe]
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr hsp)
  have hl : LinearIndependent ℚ (M.col ∘ (Subtype.val : C → ι)) := hi
  have hr : Fintype.card (Fin r) = Fintype.card C := by
    rw [← finrank_span_eq_card h.1, ← finrank_span_eq_card hl, he,
      ← M.rank_eq_finrank_span_cols, M.rank_eq_finrank_span_row]
  let a := Fintype.equivOfCardEq hr
  let I := (Subtype.val : C → ι) ∘ a
  refine ⟨I, ?_, ?_⟩
  · have hind : LinearIndependent ℚ (M.submatrix id I).col := hl.comp a a.injective
    have hn := ((isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp hind)).ne_zero
    apply Int.cast_ne_zero (α := ℚ) |>.mp
    rw [Int.cast_det]
    exact hn
  · intro j e he
    apply span_mono _ (hc j.val j.isLt (Set.mem_image_of_mem M.col he))
    rintro _ ⟨l, ⟨hl, hs⟩, rfl⟩
    obtain ⟨i, hi⟩ := a.surjective ⟨l, hbc hl⟩
    have hie : I i = l := congrArg Subtype.val hi
    exact ⟨i, show I i ∈ _ from hie.symm ▸ hs, congrArg M.col hie⟩

end Chain

/-- Adjoining the vectors one by one costs a relative index divisible by p at each
step. The test at step `j` only needs to vanish on the part of the original
lattice in `U j`, provided this subspace contains the prefix through `j`. -/
theorem power_dvd_index {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] {k : ℕ}
    (P : Submodule ℤ E) (v : Fin k → E) (U : Fin k → Submodule ℤ E)
    (f : Fin k → E →ₗ[ℤ] ZMod p) (hv : ∀ i j, i ≤ j → v i ∈ U j)
    (hp : ∀ j u, u ∈ P → u ∈ U j → f j u = 0)
    (hu : ∀ i j, i < j → f j (v i) = 0) (hd : ∀ j, f j (v j) ≠ 0) :
    p ^ k ∣ P.toAddSubgroup.index := by
  let B := fun n : ℕ => span ℤ (v '' {i | i.val < n})
  let H := fun n => (P ⊔ B n).toAddSubgroup
  have hstep (j : Fin k) : p * (H (j.val + 1)).index ∣ (H j.val).index := by
    have hb : B j.val ≤ B (j.val + 1) :=
      span_mono (Set.image_mono (fun _ hi => Nat.lt_succ_of_lt hi))
    have hle : H j.val ≤ H (j.val + 1) := sup_le_sup_left hb P
    have hm : v j ∈ H (j.val + 1) :=
      mem_sup_right (subset_span ⟨j, Nat.lt_succ_self j.val, rfl⟩)
    let d := (H j.val).relIndex (H (j.val + 1))
    have hmem : d • v j ∈ P ⊔ B j.val := (H j.val).nsmul_relIndex_mem hm
    obtain ⟨a, ha, b, hb', he⟩ := mem_sup.mp hmem
    have hB : B j.val ≤ U j ⊓ LinearMap.ker (f j) := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨hv i j (le_of_lt (show i < j from hi)), hu i j hi⟩
    have ha' : a ∈ U j := by
      rw [eq_sub_of_add_eq he]
      exact (U j).sub_mem ((U j).nsmul_mem (hv j j le_rfl) _) (hB hb').1
    have heven : p ∣ d := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have hz := congrArg (f j) he
      rw [map_add, hp j a ha ha', LinearMap.mem_ker.mp (hB hb').2, zero_add,
        map_nsmul, nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz.symm).resolve_right (hd j)
    rw [← AddSubgroup.relIndex_mul_index hle]
    exact mul_dvd_mul_right heven _
  have hdiv (n : ℕ) (hn : n ≤ k) : p ^ n * (H n).index ∣ P.toAddSubgroup.index := by
    induction n with
    | zero =>
      have hz : B 0 = ⊥ := by simp [B]
      simp [H, hz]
    | succ n ih =>
      rw [pow_succ, mul_assoc]
      exact (mul_dvd_mul_left _ (hstep ⟨n, hn⟩)).trans (ih (by omega))
  exact (dvd_mul_right _ _).trans (hdiv k le_rfl)

section Divisibility
variable {p : ℕ} [Fact p.Prime] {ι : Type} {r k : ℕ} {A : Matrix (Fin r) ι ℤ}
  {x : Fin k → ι → ZMod p} {t : Fin k → Fin r → ZMod p} {I : Fin r → ι}

/-- Entrywise rational inclusion. -/
private def ratVec : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℚ) where
  toFun u i := u i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem ratVec_mem {v : ι → Fin r → ℤ} {S : Set ι} {u : Fin r → ℤ}
    (h : u ∈ span ℤ (v '' S)) : ratVec u ∈ span ℚ ((ratVec ∘ v) '' S) := by
  let U := (span ℚ ((ratVec ∘ v) '' S)).restrictScalars ℤ
  suffices hle : span ℤ (v '' S) ≤ U.comap ratVec from hle h
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact subset_span ⟨i, hi, rfl⟩

private theorem mem_integer_span_of_mem_rational_span {v : ι → Fin r → ℤ}
    (h : LinearIndependent ℚ (ratVec ∘ v)) {S : Set ι} {u : Fin r → ℤ}
    (hu : u ∈ span ℤ (Set.range v)) (hq : ratVec u ∈ span ℚ ((ratVec ∘ v) '' S)) :
    u ∈ span ℤ (v '' S) := by
  have he : Set.range v = (v '' S) ∪ (v '' Sᶜ) := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ]
  rw [he, span_union] at hu
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hu
  have hz : ratVec b = 0 := by
    apply disjoint_def.mp (h.disjoint_span_image (disjoint_compl_right (a := S))) _ _
      (ratVec_mem hb)
    rw [map_add] at hq
    exact (Submodule.add_mem_iff_right _ (ratVec_mem ha)).mp hq
  have hb0 : b = 0 := by
    funext i
    exact Int.cast_eq_zero.mp (congrFun hz i : (b i : ℚ) = 0)
  simpa [hb0] using ha

/-- The mod-p test associated to a row parameter. -/
private def test (s : Fin r → ZMod p) : (Fin r → ℤ) →ₗ[ℤ] ZMod p where
  toFun w := s ⬝ᵥ (fun i => (w i : ZMod p))
  map_add' u v := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp [dotProduct, Finset.mul_sum, mul_left_comm]

private def prefixSpace (A : Matrix (Fin r) ι ℤ) (x : Fin k → ι → ZMod p)
    (I : Fin r → ι) (j : Fin k) : Submodule ℤ (Fin r → ℤ) :=
  ((span ℚ (((A.map (Int.castRingHom ℚ)).col ∘ I) ''
    (I ⁻¹' initialSupport x (j.val + 1)))).restrictScalars ℤ).comap ratVec

variable [Fintype ι]

private theorem prefix_test_eq_zero (h : IsList A x t) (ha : Adapted A x I)
    (j : Fin k) (u : Fin r → ℤ) (hu : u ∈ span ℤ (Set.range (A.submatrix id I).col))
    (hq : u ∈ prefixSpace A x I j) : test (t j) u = 0 := by
  have hi : LinearIndependent ℚ (ratVec ∘ (A.submatrix id I).col) := by
    apply Matrix.linearIndependent_cols_of_det_ne_zero
      (A := (A.submatrix id I).map (fun z => (z : ℚ)))
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr ha.nonsingular
  have hm := mem_integer_span_of_mem_rational_span (S := I ⁻¹' initialSupport x (j.val + 1))
    hi hu hq
  suffices hle : span ℤ ((A.submatrix id I).col '' (I ⁻¹' initialSupport x (j.val + 1))) ≤
      LinearMap.ker (test (t j)) from hle hm
  apply span_le.mpr
  rintro _ ⟨l, ⟨i, hi, he⟩, rfl⟩
  exact h.apart i j (Nat.le_of_lt_succ hi) (I l) he

private theorem quotient_mem_prefix (h : IsList A x t) (ha : Adapted A x I)
    (i j : Fin k) (hij : i ≤ j) : quotient A (x i) ∈ prefixSpace A x I j := by
  let V := span ℚ (((A.map (Int.castRingHom ℚ)).col ∘ I) '' (I ⁻¹' initialSupport x (j.val + 1)))
  change ratVec (quotient A (x i)) ∈ V
  have he : (p : ℚ) • ratVec (quotient A (x i)) =
      ∑ e, ((digits (x i) e : ℤ) : ℚ) • (A.map (Int.castRingHom ℚ)).col e := by
    funext l
    have he' := congrArg (Int.cast : ℤ → ℚ) (congrFun (multiple (h.cycle i)) l)
    simpa [ratVec, Finset.sum_apply, mulVec, dotProduct, mul_comm] using he'
  have hm : (p : ℚ) • ratVec (quotient A (x i)) ∈ V := by
    rw [he]
    apply V.sum_mem
    intro e _
    by_cases hx : x i e = 0
    · simp [digits, hx]
    exact V.smul_mem _ (ha.covers j e ⟨i, Nat.lt_succ_of_le hij, hx⟩)
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simpa [hp] using V.smul_mem (p : ℚ)⁻¹ hm

/-- Every adapted full determinant absorbs a factor of p for each
position of the list, with no condition on its lower triangle. -/
theorem IsList.power_dvd_magnitude (h : IsList A x t) (ha : Adapted A x I) :
    p ^ k ∣ Cap.magnitude A I := by
  rw [Cap.magnitude, ← Triangular.index_span_cols _ ha.nonsingular]
  exact power_dvd_index _ (fun i => quotient A (x i)) (prefixSpace A x I)
    (fun j => test (t j)) (quotient_mem_prefix h ha) (prefix_test_eq_zero h ha)
    h.upper h.diagonal


theorem valuation : Valuation := by
  intro p r k _ E _ A U x t lift list
  refine ⟨fun _ ha ↦ list.power_dvd_magnitude ha,?_⟩
  obtain ⟨I,hI⟩ := (GroupConstrainedIP.MinorBounds.independent_iff_square
    (A.map (Int.castRingHom (ZMod p)))ᵀ).mp lift.1
  rw [← transpose_submatrix,det_transpose] at hI
  have nz : (A.submatrix id I).det ≠ 0 := by
    intro z
    apply hI
    have h : ((A.submatrix id I).det : ZMod p) = 0 := by rw [z,Int.cast_zero]
    rw [Int.cast_det] at h
    exact h
  have pres : Cap.Presents A (Cap.rowSpace A) := by
    refine ⟨(GroupConstrainedIP.MinorBounds.independent_iff_square
      (A.map (Int.castRingHom ℚ))ᵀ).mpr ⟨I,?_⟩,rfl⟩
    rw [← transpose_submatrix,det_transpose]
    have he := Int.cast_ne_zero (α := ℚ) |>.mpr nz
    rw [Int.cast_det] at he
    exact he
  obtain ⟨J,ha⟩ := exists_adapted pres x
  refine ⟨J,ha,?_⟩
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr ha.nonsingular)).mp
    (list.power_dvd_magnitude ha)
end Divisibility

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Link
