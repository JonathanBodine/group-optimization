import GroupOptimization.Affine.Endpoints
import GroupOptimization.Affine.TwoRows

/-!
# The nonunit determinant case

Paper II, Claim I.B. Work with the integer numerator Y = dZ. A minor
of order k is represented by d det(Y) = d^k x, including k = 0. This
avoids reducing any fraction modulo a prime.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra

variable {ι κ : Type} {a h d e : ℤ} {Y T U : Matrix ι κ ℤ}

/-- Conditions on the two scalar factors, with e = a+1. -/
structure Ratio (a h d : ℤ) : Prop where
  large : 3 ≤ a
  branch : h = 1 ∨ h = 2
  eq : d = h*(a+1)-1

theorem Ratio.min (r : Ratio a h d) : 3 ≤ d := by
  obtain ⟨ha,hb,he⟩ := r
  rcases hb with rfl|rfl <;> omega

theorem Ratio.ne (r : Ratio a h d) : d ≠ 0 := (by linarith [r.min] : 0 < d).ne'

/-- The scaled minor promise on an integer numerator. -/
def Scaled (a d : ℤ) (Y : Matrix ι κ ℤ) : Prop :=
  ∀ k (f : Fin k → ι) (g : Fin k → κ),
    ∃ x, Allowed a x ∧ d * (Y.submatrix f g).det = d^k * x

theorem Scaled.entry (hy : Scaled a d Y) (hd : d ≠ 0) (i : ι) (j : κ) : Allowed a (Y i j) := by
  obtain ⟨x,hx,he⟩ := hy 1 (fun _ ↦ i) (fun _ ↦ j)
  rw [det_fin_one, pow_one] at he
  have hx' : Y i j = x := mul_left_cancel₀ hd he
  rwa [hx']

theorem Scaled.two (hy : Scaled a d Y) (hd : d ≠ 0)
    (f : Fin 2 → ι) (g : Fin 2 → κ) : d ∣ (Y.submatrix f g).det := by
  obtain ⟨x,_,he⟩ := hy 2 f g
  rw [pow_two, mul_assoc] at he
  exact ⟨x,mul_left_cancel₀ hd he⟩

theorem det_pencil {k : ℕ} {U : Mat ℤ k k} (T : Mat ℤ k k)
    (h : Cross U) (d e : ℤ) :
    d * (d • T + e • U).det = d^k * (d*T.det + e*slope T U) := by
  have hv (b : ℤ) : (d • T + b • U).det = (d • T).det + b * slope (d • T) U :=
    h.det (d • T) id id b
  have he := hv (-d)
  rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, det_smul, det_smul,
    Fintype.card_fin] at he
  rw [hv, det_smul, Fintype.card_fin]
  unfold slope at he ⊢
  linear_combination e * he

theorem scaled_iff (hd : d ≠ 0) (he : Y = d • T + e • U) (hu : Cross U) :
    Scaled a d Y ↔ ∀ k (f : Fin k → ι) (g : Fin k → κ),
      Allowed a (d*(T.submatrix f g).det + e*slope (T.submatrix f g) (U.submatrix f g)) := by
  have h (k : ℕ) (f : Fin k → ι) (g : Fin k → κ) :
      d * (Y.submatrix f g).det =
        d^k * (d*(T.submatrix f g).det + e*slope (T.submatrix f g) (U.submatrix f g)) := by
    rw [he]
    exact det_pencil _ (hu.sub f g) _ _
  constructor
  · intro hy k f g
    obtain ⟨x,hx,hx'⟩ := hy k f g
    rwa [mul_left_cancel₀ (pow_ne_zero k hd) ((h k f g).symm.trans hx')]
  · exact fun hy k f g ↦ ⟨_,hy k f g,h k f g⟩

/-- Reduction modulo the denominator in order two. The identity
h(a+1)=d+1 gives an explicit inverse of a+1 modulo d. -/
theorem Ratio.zero_two (r : Ratio a h d) {T U : Mat ℤ 2 2}
    (hd : d ∣ (d • T + (a+1) • U).det) (hu : Ternary U) : U.det = 0 := by
  have dvd : d ∣ (a+1)^2 * U.det := by
    apply (dvd_sub_left hd).mp
    refine ⟨-(d*T.det + (a+1)*(T 0 0*U 1 1 + T 1 1*U 0 0 - T 0 1*U 1 0 - T 1 0*U 0 1)), ?_⟩
    simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have dvd' : d ∣ U.det := by
    obtain ⟨z,hz⟩ := dvd
    refine ⟨h^2*z - (d+2)*U.det, ?_⟩
    rw [r.eq] at hz ⊢
    linear_combination h^2 * hz
  have hb : |U.det| ≤ 2 := by
    have hp (i j k l) : |U i j * U k l| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (hu i j) (hu k l) (abs_nonneg _) (by norm_num)
    rw [det_fin_two]
    exact (abs_sub _ _).trans (add_le_add (hp _ _ _ _) (hp _ _ _ _))
  rw [← Int.natCast_natAbs] at hb
  have := r.min
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd' (by omega)

theorem Scaled.cross (hy : Scaled a d Y) (r : Ratio a h d)
    (he : Y = d • T + (a+1) • U) (hu : Ternary U) : Cross U := by
  intro i j k l
  let f := ![i,k]
  let g := ![j,l]
  have hd := hy.two r.ne f g
  rw [he] at hd
  have hz := r.zero_two (T := T.submatrix f g) (U := U.submatrix f g)
    hd (fun _ _ ↦ hu _ _)
  rw [det_fin_two, sub_eq_zero] at hz
  exact hz

end GroupOptimization.Affine
