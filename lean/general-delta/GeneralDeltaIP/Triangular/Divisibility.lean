import GeneralDeltaIP.Triangular.Adapted
import GeneralDeltaIP.Triangular.Index
import GeneralDeltaIP.Triangular.Pairing

/-!
# Divisibility on adapted bases

The integer span of an independent family meets the rational span of a
subfamily in exactly its integer span. This makes the cocycle test vanish
on the part of the selected lattice supported in a prefix. Testing the
half-cycle vectors then supplies the even indices from `pow_two_dvd_index`.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Submodule

variable {ι : Type} {r k : ℕ} {A : Matrix (Fin r) ι ℤ}
  {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2} {I : Fin r → ι}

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

/-- The mod-two test associated to a row parameter. -/
private def test (s : Fin r → ZMod 2) : (Fin r → ℤ) →ₗ[ℤ] ZMod 2 where
  toFun w := s ⬝ᵥ (fun i => (w i : ZMod 2))
  map_add' u v := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp [dotProduct, Finset.mul_sum, mul_left_comm]

private def prefixSpace (A : Matrix (Fin r) ι ℤ) (x : Fin k → ι → ZMod 2)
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

private theorem halfCycle_mem_prefix (h : IsList A x t) (ha : Adapted A x I)
    (i j : Fin k) (hij : i ≤ j) : halfCycle A (x i) ∈ prefixSpace A x I j := by
  let V := span ℚ (((A.map (Int.castRingHom ℚ)).col ∘ I) '' (I ⁻¹' initialSupport x (j.val + 1)))
  change ratVec (halfCycle A (x i)) ∈ V
  have he : (2 : ℚ) • ratVec (halfCycle A (x i)) =
      ∑ e, ((digits (x i) e : ℤ) : ℚ) • (A.map (Int.castRingHom ℚ)).col e := by
    funext l
    have he' := congrArg (Int.cast : ℤ → ℚ) (congrFun (twice_halfCycle (h.cycle i)) l)
    simpa [ratVec, Finset.sum_apply, mulVec, dotProduct, mul_comm] using he'
  have hm : (2 : ℚ) • ratVec (halfCycle A (x i)) ∈ V := by
    rw [he]
    apply V.sum_mem
    intro e _
    by_cases hx : x i e = 0
    · simp [digits, hx]
    exact V.smul_mem _ (ha.covers j e ⟨i, Nat.lt_succ_of_le hij, hx⟩)
  simpa using V.smul_mem (2 : ℚ)⁻¹ hm

/-- Every adapted full determinant absorbs a factor of two for each
position of the list, with no condition on its lower triangle. -/
theorem IsList.pow_two_dvd_magnitude (h : IsList A x t) (ha : Adapted A x I) :
    2 ^ k ∣ Cap.magnitude A I := by
  rw [Cap.magnitude, ← index_span_cols _ ha.nonsingular]
  exact pow_two_dvd_index _ (fun i => halfCycle A (x i)) (prefixSpace A x I)
    (fun j => test (t j)) (halfCycle_mem_prefix h ha) (prefix_test_eq_zero h ha)
    h.upper h.diagonal

end GroupOptimization.GeneralDeltaIP.Triangular
