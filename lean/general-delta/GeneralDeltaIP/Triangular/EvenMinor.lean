import GeneralDeltaIP.Triangular.Length
import GeneralDeltaIP.Saturation.OddMinor

/-!
# Zero pairing rules out full determinants congruent to two modulo four

Choose a nonzero binary relation on the selected columns. Replacing one
of its participating columns by the half-sum halves the determinant.
Every parameter vanishing on the selected columns gives a disjoint test,
so the half-sum remains in their binary span. Thus the new determinant
is still even. The original determinant was divisible by four.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Submodule Binary

variable {ι : Type} [Fintype ι] {r : ℕ} {A : Matrix (Fin r) ι ℤ}

/-- If an integral combination supported on the selected columns is even,
its half still reduces into their binary span whenever the pairing vanishes. -/
theorem half_mem_span_of_zero (hz : maxLength A = 0) (I : Fin r → ι)
    {u : ι → ℤ} (hs : ∀ e, e ∉ Set.range I → u e = 0) {w : Fin r → ℤ}
    (hw : (2 : ℤ) • w = A *ᵥ u) :
    (fun i => (w i : ZMod 2)) ∈
      span (ZMod 2) (Set.range ((A.submatrix id I).map (Int.castRingHom (ZMod 2))).col) := by
  let x := fun e => (u e : ZMod 2)
  have hx : x ∈ dual (Binary.rowSpace A) := by
    rw [cycle_iff]
    funext i
    have h := congrArg (Int.cast : ℤ → ZMod 2) (congrFun hw.symm i)
    simpa [mulVec, dotProduct, x, show (2 : ZMod 2) = 0 by decide] using h
  rw [← dual_dual (span _ _)]
  apply mem_dual.mpr
  intro t ht
  have ht' (e : ι) (he : e ∈ Set.range I) : cocycle A t e = 0 := by
    obtain ⟨i, rfl⟩ := he
    rw [cocycle, vecMul, dotProduct_comm]
    exact mem_dual.mp ht _ (subset_span ⟨i, rfl⟩)
  have hd : Apart x (cocycle A t) := by
    intro e he
    exact ht' e (by_contra fun hn => he (by simp [x, hs e hn]))
  rw [← pairing_eq_of_twice hx hd (fun _ => rfl)
    (fun e he => hs e (fun hm => he (ht' e hm))) hw]
  exact maxLength_eq_zero_iff.mp hz _ hx _ hd

private theorem even_det_updateCol {M : Matrix (Fin r) (Fin r) ℤ}
    (hd : (M.map (Int.castRingHom (ZMod 2))).det = 0) (j : Fin r) {w : Fin r → ℤ}
    (hm : (fun i => (w i : ZMod 2)) ∈
      span (ZMod 2) (Set.range (M.map (Int.castRingHom (ZMod 2))).col)) :
    (2 : ℤ) ∣ (M.updateCol j w).det := by
  let N := M.map (Int.castRingHom (ZMod 2))
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun _).mp hm
  have he : (M.updateCol j w).map (Int.castRingHom (ZMod 2)) =
      N.updateCol j (fun k => ∑ i, c i • N k i) := by
    ext i l
    by_cases hl : l = j
    · subst l
      simp only [Matrix.map_apply, updateCol_self]
      simpa [N, Finset.sum_apply] using (congrFun hc i).symm
    · simp [N, updateCol_ne hl]
  have hdet := congrArg Matrix.det he
  rw [det_updateCol_sum, show N.det = 0 from hd, smul_zero] at hdet
  have hcast : ((M.updateCol j w).det : ZMod 2) = 0 := by
    rw [Int.cast_det]
    exact hdet
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast

/-- For a fixed lift with zero pairing, no full determinant is twice an
odd integer. Repeated labels are allowed. -/
theorem four_dvd_det_of_even (hz : maxLength A = 0) (I : Fin r → ι)
    (he : (2 : ℤ) ∣ (A.submatrix id I).det) :
    (4 : ℤ) ∣ (A.submatrix id I).det := by
  classical
  let M := A.submatrix id I
  let N := M.map (Int.castRingHom (ZMod 2))
  have hd : N.det = 0 := by
    have h : (M.det : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using he)
    rw [Int.cast_det] at h
    exact h
  have hdep : ¬ LinearIndependent (ZMod 2) N.col := by
    rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det, hd]
    exact not_isUnit_zero
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hj' : digits c j = 1 := by
    have hcj := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hj
    rw [digits, hcj]
    decide
  let z := fun k => ∑ i, digits c i • M k i
  have hev (k : Fin r) : (2 : ℤ) ∣ z k := by
    have h : (z k : ZMod 2) = 0 := by
      simpa [z, N, Finset.sum_apply] using congrFun hc k
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  choose w hw using hev
  have hw' : z = (2 : ℤ) • w := funext hw
  let u : ι → ℤ := ∑ i, Pi.single (I i) (digits c i)
  have hsu (e : ι) (he : e ∉ Set.range I) : u e = 0 := by
    unfold u
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => Pi.single_eq_of_ne (fun h => he ⟨i, h.symm⟩) _)
  have hu : (2 : ℤ) • w = A *ᵥ u := by
    rw [← hw']
    unfold u
    rw [mulVec_sum]
    funext i
    simp [z, M, Finset.sum_apply, mulVec_single, mul_comm]
  have hd' := even_det_updateCol (M := M) hd j (half_mem_span_of_zero hz I hsu hu)
  have hdet : (M.updateCol j z).det = digits c j • M.det := M.det_updateCol_sum j (digits c)
  rw [hw', det_updateCol_smul, hj', one_smul] at hdet
  change (4 : ℤ) ∣ M.det
  omega

end GroupOptimization.GeneralDeltaIP.Triangular
