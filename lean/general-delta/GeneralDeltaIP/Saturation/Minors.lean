import GeneralDeltaIP.Saturation.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Binary rank loss divides every integral determinant

Whenever the reduced rows are dependent, a nontrivial binary relation gives
an even sum of rows. Replace one of the participating rows by half this sum.
The determinant halves and the containing binary space grows by at most one
dimension. This avoids any choice of pivot order or nonvanishing minors.
-/

set_option autoImplicit false

open Module Matrix

namespace GroupOptimization.GeneralDeltaIP.Saturation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem halve_det (A : Matrix ι ι ℤ) (U : Submodule (ZMod 2) (ι → ZMod 2))
    (h : ∀ i, (fun j => (A i j : ZMod 2)) ∈ U) (hU : finrank (ZMod 2) U < Fintype.card ι) :
    ∃ (B : Matrix ι ι ℤ) (V : Submodule (ZMod 2) (ι → ZMod 2)),
      A.det = 2 * B.det ∧ (∀ i, (fun j => (B i j : ZMod 2)) ∈ V) ∧
      finrank (ZMod 2) V ≤ finrank (ZMod 2) U + 1 := by
  let r : ι → U := fun i => ⟨_, h i⟩
  have hdep : ¬ LinearIndependent (ZMod 2) r :=
    fun hi => hU.not_ge hi.fintype_card_le_finrank
  obtain ⟨f, hf, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let c : ι → ℤ := fun i => (f i).val
  have hck : c k = 1 := by
    have hfk : f k = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hk
    unfold c
    rw [hfk]
    decide
  have heven (j : ι) : (2 : ℤ) ∣ (∑ i, c i • A i) j := by
    have hj := congrArg (fun x : U => x.val j) hf
    have hz : (((∑ i, c i • A i) j : ℤ) : ZMod 2) = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, c,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      simpa [r, Finset.sum_apply] using hj
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  choose w hw using heven
  have hw' : ∑ i, c i • A i = (2 : ℤ) • w := funext hw
  let v : ι → ZMod 2 := fun j => (w j : ZMod 2)
  refine ⟨A.updateRow k w, U ⊔ Submodule.span (ZMod 2) {v}, ?_, ?_, ?_⟩
  · have heq := A.det_updateRow_sum k c
    rw [hw', det_updateRow_smul, hck, one_smul] at heq
    exact heq.symm
  · intro i
    by_cases hi : i = k
    · subst i
      simp only [updateRow_self]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))
    · simp only [updateRow_ne hi]
      exact Submodule.mem_sup_left (h i)
  · have hd : finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) ≤ 1 := by
      by_cases hv : v = 0
      · rw [hv, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
        exact Nat.zero_le _
      · exact le_of_eq (finrank_span_singleton hv)
    have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {v})
    omega

/-- A codimension of at least `d` forces a factor of `2^d`. -/
theorem pow_two_dvd_det (A : Matrix ι ι ℤ) (U : Submodule (ZMod 2) (ι → ZMod 2))
    (h : ∀ i, (fun j => (A i j : ZMod 2)) ∈ U) {d : ℕ}
    (hd : d + finrank (ZMod 2) U ≤ Fintype.card ι) : (2 : ℤ) ^ d ∣ A.det := by
  induction d generalizing A U with
  | zero => simp
  | succ d ih =>
    obtain ⟨B, V, heq, hB, hV⟩ := halve_det A U h (by omega)
    rw [heq, pow_succ']
    exact mul_dvd_mul_left _ (ih B V hB (by omega))

/-- A nonzero minor bounds the codimension of the containing space. -/
theorem corank_le_log_det (A : Matrix ι ι ℤ) (U : Submodule (ZMod 2) (ι → ZMod 2))
    (h : ∀ i, (fun j => (A i j : ZMod 2)) ∈ U) (hA : A.det ≠ 0) :
    Fintype.card ι - finrank (ZMod 2) U ≤ Nat.log 2 A.det.natAbs := by
  have hu := U.finrank_le
  rw [finrank_pi] at hu
  have hd := pow_two_dvd_det A U h (Nat.sub_add_cancel hu).le
  apply Nat.le_log_of_pow_le (by decide)
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hA)
  simpa using Int.natAbs_dvd_natAbs.mpr hd

end GroupOptimization.GeneralDeltaIP.Saturation
