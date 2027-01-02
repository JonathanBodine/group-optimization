import TrimodularChallenges.Chart
import TrimodularIP.Reduction.SmallMatrix

/-!
# Prime-index lattice tests in Lemma 3.2

The same determinant argument as in Proposition 2.3 supplies the kernel
of every nonzero modular row. This file treats the arithmetic part of
the chart, before the bounds on the tight and loose rows are used.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Circuits PrimeBasis Finset
open scoped Classical

variable {n : ℕ} {p : ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
  {v : Fin n → ℝ} {u H : Fin n → ℤ}

theorem cast_dot_chart (a b : Fin n → ℤ) :
    ((a ⬝ᵥ b : ℤ) : ℝ) = realVec a ⬝ᵥ realVec b := by
  simp [dotProduct]

theorem det_isUnit (hB : B.det ≠ 0) : IsUnit (realMat B).det :=
  isUnit_iff_ne_zero.mpr (by rw [realMat_det]; exact_mod_cast hB)

/-- The signed adjugate is the scaled inverse. -/
theorem scaledInverse (hB : B.det ≠ 0) (hd : |B.det| = p) :
    ∃ C : Matrix (Fin n) (Fin n) ℤ, C * B = p • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      realMat C = (p : ℝ) • (realMat B)⁻¹ := by
  have hc : ∃ C : Matrix (Fin n) (Fin n) ℤ, C * B = p • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rcases le_total 0 B.det with hp | hn
    · exact ⟨B.adjugate,by rw [← hd,abs_of_nonneg hp,adjugate_mul]⟩
    · exact ⟨-B.adjugate,by rw [← hd,abs_of_nonpos hn,neg_smul,neg_mul,adjugate_mul]⟩
  obtain ⟨C,hc⟩ := hc
  refine ⟨C,hc,?_⟩
  have hm : realMat C * realMat B = (p : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← realMat_product,hc]
    ext i j
    simp only [realMat,Matrix.map_apply,Int.coe_castRingHom,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Int.cast_mul]
    split <;> simp
  rw [← mul_nonsing_inv_cancel_right (realMat B) (realMat C) (det_isUnit hB),
      hm,Matrix.smul_mul,Matrix.one_mul]

theorem outside_chart (hB : B.det ≠ 0) (hv : ¬IntegralPoint v)
    (hu : realMat B *ᵥ v = realVec u) : ¬ ∃ x, B *ᵥ x = u := by
  rintro ⟨x,rfl⟩
  rw [realVec_mulVec] at hu
  exact hv ⟨x,mulVec_injective_of_det_ne_zero (det_isUnit hB).ne_zero hu.symm⟩

theorem chart_congruence (hp : p = 2 ∨ p = 3) (hd : |B.det| = p)
    (hu : realMat B *ᵥ v = realVec u)
    (hk : ∀ x, p ∣ H ⬝ᵥ (B *ᵥ x)) (hne : ¬ p ∣ H ⬝ᵥ u) :
    ChartTest B v u p H := by
  have hB : B.det ≠ 0 := abs_pos.mp (by omega)
  have ha : ∃ i, ¬ p ∣ H i := by
    by_contra! he
    exact hne (dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (he i) (u i))
  refine ⟨hk,hne,fun y ↦ ?_⟩
  have eq : realMat B *ᵥ (v + (realMat B)⁻¹ *ᵥ realVec y) = realVec (u + y) := by
    rw [mulVec_add,hu,mulVec_mulVec,mul_nonsing_inv _ (det_isUnit hB),one_mulVec]
    ext; simp
  have iff' : IntegralPoint (v + (realMat B)⁻¹ *ᵥ realVec y) ↔ ∃ x, B *ᵥ x = u + y := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,realVec_injective (by rw [realVec_mulVec,hx,eq])⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,mulVec_injective_of_det_ne_zero (det_isUnit hB).ne_zero
        (by rw [← realVec_mulVec,hx,eq])⟩
  rw [iff', lattice hp hd ha hk, dotProduct_add, Int.modEq_iff_dvd, sub_eq_add_neg, ← neg_add, dvd_neg]

theorem chart_denominator (hB : B.det ≠ 0) (hb : |B.det| ≤ 3) (hd : |B.det| = p)
    (hv : ¬IntegralPoint v) (hu : realMat B *ᵥ v = realVec u) :
    LeastDenominator v p ∧ (p = 2 ∨ p = 3) ∧ ∃ H, ChartTest B v u p H := by
  have hp0 : 0 < p := hd ▸ abs_pos.mpr hB
  obtain ⟨C,_,hc⟩ := scaledInverse hB hd
  have hc' : realVec (C *ᵥ u) = (p : ℝ) • v := by
    rw [realVec_mulVec,hc,← hu,smul_mulVec,mulVec_mulVec,nonsing_inv_mul _ (det_isUnit hB),
      one_mulVec]
  have hone : p ≠ 1 := by
    intro hp
    exact hv ⟨C *ᵥ u,by simpa [hp] using hc'⟩
  have hp : p = 2 ∨ p = 3 := by omega
  obtain ⟨H,hk,hn⟩ := detects hp hd u (outside_chart hB hv hu)
  refine ⟨⟨hp0,⟨_,hc'⟩,?_⟩,hp,H,chart_congruence hp hd hu hk hn⟩
  rintro d ⟨x,hx⟩
  have eq : B *ᵥ x = d • u := by
    apply realVec_injective
    rw [realVec_mulVec,hx,mulVec_smul,hu]
    ext; simp
  have hdiv := hk x
  rw [eq,dotProduct_smul,smul_eq_mul] at hdiv
  have hprime : Prime p := by rcases hp with rfl|rfl <;> norm_num
  exact (hprime.dvd_mul.mp hdiv).resolve_right hn

theorem cast_row_chart (a : Fin n → ℤ) (C : Matrix (Fin n) (Fin n) ℤ) :
    realVec (a ᵥ* C) = realVec a ᵥ* realMat C := by
  ext j
  simp [vecMul,dotProduct,realMat]

/-- Scaled transformed row and its value on every chart vector. -/
theorem scaledRow (hB : B.det ≠ 0) (hd : |B.det| = p) (a : Fin n → ℤ) :
    ∃ H : Fin n → ℤ,
      realVec H = (p : ℝ) • (realVec a ᵥ* (realMat B)⁻¹) ∧
      (∀ x, H ⬝ᵥ (B *ᵥ x) = p * (a ⬝ᵥ x)) ∧
      ∀ z : Fin n → ℝ, realVec H ⬝ᵥ (realMat B *ᵥ z) = p * (realVec a ⬝ᵥ z) := by
  obtain ⟨C,hcb,hc⟩ := scaledInverse hB hd
  have he : realVec (a ᵥ* C) = (p : ℝ) • (realVec a ᵥ* (realMat B)⁻¹) := by
    rw [cast_row_chart,hc,vecMul_smul]
  refine ⟨a ᵥ* C,he,fun x ↦ ?_,fun z ↦ ?_⟩
  · rw [← dotProduct_mulVec,mulVec_mulVec,hcb,smul_mulVec,one_mulVec,
      dotProduct_smul,smul_eq_mul]
  rw [he,smul_dotProduct,← dotProduct_mulVec,mulVec_mulVec,
    nonsing_inv_mul _ (det_isUnit hB),one_mulVec,smul_eq_mul]

/-- A transformed row is integral if the original evaluation at the
fractional vertex is integral. The converse is immediate from u = Bv. -/
theorem tight_row_integral (hp : p = 2 ∨ p = 3) (hd : |B.det| = p)
    (hv : ¬IntegralPoint v) (hu : realMat B *ᵥ v = realVec u)
    (a : Fin n → ℤ) (d : ℤ) (ha : realVec a ⬝ᵥ v = d) :
    ∃ r : Fin n → ℤ, realVec r = realVec a ᵥ* (realMat B)⁻¹ := by
  have hB : B.det ≠ 0 := abs_pos.mp (by omega)
  obtain ⟨H,hh,hk,he⟩ := scaledRow hB hd a
  have he' := he v
  rw [hu,← cast_dot_chart,ha] at he'
  have hdiv : p ∣ H ⬝ᵥ u := ⟨d,by exact_mod_cast he'⟩
  have ha' : ∀ j, p ∣ H j := by
    intro j
    by_contra hn
    exact outside_chart hB hv hu
      ((lattice hp hd ⟨j,hn⟩ (fun x ↦ ⟨_,hk x⟩) u).mpr hdiv)
  choose r hr using ha'
  have hzero : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  refine ⟨r,?_⟩
  ext j
  have ej := congrFun hh j
  rw [realVec_apply,hr,Int.cast_mul,Pi.smul_apply,smul_eq_mul] at ej
  exact mul_left_cancel₀ hzero ej

/-- Conversely, the transformed row of any nonintegral evaluation
has a nonzero value on u modulo p. -/
theorem loose_row_test (hp : p = 2 ∨ p = 3) (hd : |B.det| = p)
    (hu : realMat B *ᵥ v = realVec u) (a : Fin n → ℤ)
    (ha : ∀ d : ℤ, realVec a ⬝ᵥ v ≠ d) :
    ∃ H, realVec H = (p : ℝ) • (realVec a ᵥ* (realMat B)⁻¹) ∧ ChartTest B v u p H := by
  have hB : B.det ≠ 0 := abs_pos.mp (by omega)
  obtain ⟨H,hh,hk,he⟩ := scaledRow hB hd a
  refine ⟨H,hh,chart_congruence hp hd hu (fun x ↦ ⟨_,hk x⟩) ?_⟩
  rintro ⟨d,hd'⟩
  have he' := he v
  rw [hu,← cast_dot_chart,hd',Int.cast_mul] at he'
  have hzero : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  exact ha d (mul_left_cancel₀ hzero he'.symm)

end GroupOptimization.TrimodularIP
