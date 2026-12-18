import GroupOptimization.Affine.Alphabet

/-!
# Recovering the endpoint matrices

Paper II, Claim I.A. Work first on the two by two minors. If a minor
of T is two then both its signed terms are positive. At each nonzero
entry of T the corresponding entry of T-U has the same weak sign.
The quadratic coefficient therefore cannot be negative. This also
handles the small parameter three, without evaluating any larger
determinant modulo the parameter.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra

variable {ι κ : Type} {a x y p q : ℤ} {T U : Matrix ι κ ℤ}

theorem det_line_two (T U : Mat ℤ 2 2) (a : ℤ) :
    (line a T U).det = atParam a T.det U.det + a*(a+1)*(T-U).det := by
  simp only [det_fin_two, line_apply, atParam, Matrix.sub_apply]
  ring

private theorem weak_sign (hx : |x| ≤ 1) (hp : |p| ≤ 1) : 0 ≤ x*(x-p) := by
  have := abs_le.mp hp
  rcases ternary_cases hx with rfl|rfl|rfl <;> omega

private theorem weak_product (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |x*y| ≤ 1 ∧ 0 ≤ (x*y)*((x-p)*(y-q)) := by
  constructor
  · rw [abs_mul]
    simpa using mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  · convert mul_nonneg (weak_sign hx hp) (weak_sign hy hq) using 1
    ring

private theorem det_sign {T U : Mat ℤ 2 2} (ht : Ternary T) (hu : Ternary U) :
    |T.det| ≤ 2 ∧ (T.det = 2 → 0 ≤ (T-U).det) ∧ (T.det = -2 → (T-U).det ≤ 0) := by
  rw [det_fin_two, det_fin_two]
  simp only [Matrix.sub_apply]
  obtain ⟨h₀,h₁⟩ := weak_product (ht 0 0) (ht 1 1) (hu 0 0) (hu 1 1)
  obtain ⟨h₂,h₃⟩ := weak_product (ht 0 1) (ht 1 0) (hu 0 1) (hu 1 0)
  rw [abs_le] at h₀ h₂ ⊢
  refine ⟨by omega, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show T 0 0 * T 1 1 = 1 by omega, one_mul] at h₁
    rw [show T 0 1 * T 1 0 = -1 by omega, neg_one_mul] at h₃
    omega
  · rw [show T 0 0 * T 1 1 = -1 by omega, neg_one_mul] at h₁
    rw [show T 0 1 * T 1 0 = 1 by omega, one_mul] at h₃
    omega

theorem det_sub_two {T U : Mat ℤ 2 2} (ha : 3 ≤ a) (ht : Ternary T) (hu : Ternary U)
    (h : Allowed a (line a T U).det) : (T-U).det = 0 := by
  obtain ⟨c,d,hc,hd,he⟩ := h.pair
  rw [det_line_two] at he
  unfold atParam at he
  obtain ⟨hb,hh,hl⟩ := det_sign ht hu
  have hb' := (det_sign hu ht).1
  have dvd : a+1 ∣ U.det-d :=
    ⟨U.det-d-T.det+c-a*(T-U).det, by linarith⟩
  rw [small_equal dvd (by omega)] at he
  have eq : c = T.det + a*(T-U).det := by
    apply mul_left_cancel₀ (show a+1 ≠ 0 by omega)
    linarith
  rw [abs_le] at hb hc
  rcases lt_trichotomy (T-U).det 0 with hneg|heq|hpos
  · have := mul_le_mul_of_nonneg_left (show (T-U).det ≤ -1 by omega) (show 0 ≤ a by omega)
    have := hh (by nlinarith)
    omega
  · exact heq
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ (T-U).det by omega) (show 0 ≤ a by omega)
    have := hl (by nlinarith)
    omega

theorem line_cross (ha : 3 ≤ a) (ht : Ternary T) (hu : Ternary U)
    (h : Alphabet a (line a T U)) : Cross (T-U) := by
  intro i j r c
  have he := h 2 ![i,r] ![j,c]
  rw [line_sub] at he
  have hz := det_sub_two ha (fun _ _ ↦ ht _ _) (fun _ _ ↦ hu _ _) he
  rw [det_fin_two, sub_eq_zero] at hz
  exact hz

/-- Claim I.A, for any entrywise ternary decomposition. -/
theorem endpoints [Fintype κ] (ha : 3 ≤ a) (ht : Ternary T) (hu : Ternary U)
    (h : Alphabet a (line a T U)) :
    TotallyUnimodular T ∧ TotallyUnimodular U ∧ ((T-U).map (Int.castRingHom ℚ)).rank ≤ 1 := by
  have hx := line_cross ha ht hu h
  have hm (k : ℕ) (f : Fin k → ι) (g : Fin k → κ) :
      ∃ c d, |c| ≤ 1 ∧ |d| ≤ 1 ∧ atParam a (T.submatrix f g).det (U.submatrix f g).det =
        atParam a c d := by
    rw [← line_det hx]
    exact (h k f g).pair
  have hu' : TotallyUnimodular U := by
    apply tu_of_congr (show 4 ≤ a+1 by omega) hu
    intro k f g
    obtain ⟨c,d,_,hd,he⟩ := hm k f g
    refine ⟨d, hd, (U.submatrix f g).det-d-(T.submatrix f g).det+c, ?_⟩
    unfold atParam at he
    linarith
  refine ⟨?_, hu', hx.rank⟩
  intro k f g _ _
  obtain ⟨c,d,hc,hd,he⟩ := hm k f g
  unfold atParam at he
  have dvd : a+1 ∣ (U.submatrix f g).det-d :=
    ⟨(U.submatrix f g).det-d-(T.submatrix f g).det+c, by linarith⟩
  have hb := tu_minor hu' f g
  rw [small_equal dvd (by omega)] at he
  have eq : (T.submatrix f g).det = c := by
    apply mul_left_cancel₀ (show a+1 ≠ 0 by omega)
    linarith
  exact (sign_iff_abs_le _).mpr (eq.symm ▸ hc)

/-- The endpoint at zero, by inspecting the numerical value. -/
def leftOf (a x : ℤ) := if |x| = a then 0 else x.sign

/-- The endpoint at minus one, by inspecting the numerical value. -/
def rightOf (a x : ℤ) := if |x| = 1 then x.sign else if |x| = a+1 then 0 else -x.sign

theorem int_sign (x : ℤ) : x.sign = if x = 0 then 0 else if x < 0 then -1 else 1 := by
  split_ifs with hx hy
  · simp [hx]
  · exact Int.sign_eq_neg_one_of_neg hy
  · exact Int.sign_eq_one_of_pos (by omega)

set_option maxHeartbeats 700000 in
theorem decompose (ha : 3 ≤ a) (hx : Allowed a x) :
    x = atParam a (leftOf a x) (rightOf a x) := by
  obtain ⟨c,d,hc,hd,rfl⟩ := hx.pair
  have he : leftOf a (atParam a c d) = c ∧ rightOf a (atParam a c d) = d := by
    rcases ternary_cases hc with rfl|rfl|rfl <;>
      rcases ternary_cases hd with rfl|rfl|rfl <;>
      simp only [leftOf, rightOf, atParam, ← Int.natCast_natAbs, int_sign] <;> split_ifs <;> omega
  rw [he.1, he.2]

theorem left_ternary (T : Matrix ι κ ℤ) (a : ℤ) : Ternary (T.map (leftOf a)) := by
  intro i j
  simp only [Matrix.map_apply, leftOf, int_sign]
  split_ifs <;> norm_num

theorem right_ternary (T : Matrix ι κ ℤ) (a : ℤ) : Ternary (T.map (rightOf a)) := by
  intro i j
  simp only [Matrix.map_apply, rightOf, int_sign]
  split_ifs <;> norm_num

theorem decompose_matrix {A : Matrix ι κ ℤ} (ha : 3 ≤ a) (h : Alphabet a A) :
    A = line a (A.map (leftOf a)) (A.map (rightOf a)) := by
  ext i j
  rw [line_apply]
  exact decompose ha (h.entries i j)

end GroupOptimization.Affine
