import GroupOptimization.Affine.Rank

/-!
# Allowed numerical determinants

The allowed set is symmetric about zero and the
parameter can be replaced by its reflection about minus one half.
We include every square minor, even one using repeated indices.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra

variable {a x y m c d : ℤ} {ι κ : Type} {T U A : Matrix ι κ ℤ}

/-- The allowed minor values S(a) in Theorems 15.5 and 15.6. -/
def Allowed (a x : ℤ) : Prop :=
  x = 0 ∨ |x| = 1 ∨ |x| = |a| ∨ |x| = |a+1| ∨ |x| = |2*a+1|

/-- The four exceptional parameters are omitted in the numerical questions. -/
def Admissible (a : ℤ) : Prop := a ≠ -3 ∧ a ≠ -2 ∧ a ≠ 1 ∧ a ≠ 2

/-- The numerical promise of Theorem 15.5, at a given parameter. -/
def Alphabet (a : ℤ) (A : Matrix ι κ ℤ) : Prop :=
  ∀ k (f : Fin k → ι) (g : Fin k → κ), Allowed a (A.submatrix f g).det

theorem allowed_abs : Allowed a x ↔ Allowed a |x| := by simp [Allowed]

theorem Allowed.congr_abs (h : Allowed a x) (he : |x| = |y|) : Allowed a y := by
  rw [allowed_abs, ← he, ← allowed_abs]
  exact h

theorem allowed_neg : Allowed a (-x) ↔ Allowed a x := by simp [Allowed]

theorem allowed_reflect (a x : ℤ) : Allowed (-1-a) x ↔ Allowed a x := by
  unfold Allowed
  simp only [← Int.natCast_natAbs]
  omega

theorem Allowed.small (ha : a = 0 ∨ 3 ≤ a) (h : Allowed a x) : |x| ≠ 2 := by
  unfold Allowed at h
  simp only [← Int.natCast_natAbs] at h ⊢
  omega

theorem Allowed.unit (h : Allowed 0 x) : |x| ≤ 1 := by
  unfold Allowed at h
  simp only [← Int.natCast_natAbs] at h ⊢
  omega

theorem Admissible.normalize (ha : Admissible a) :
    ∃ b : ℤ, (b = 0 ∨ 3 ≤ b) ∧ ∀ x, Allowed b x ↔ Allowed a x := by
  unfold Admissible at ha
  by_cases h : 0 ≤ a
  · exact ⟨a, by omega, fun _ ↦ Iff.rfl⟩
  · exact ⟨-1-a, by omega, allowed_reflect a⟩

theorem Alphabet.entries (h : Alphabet a A) (i : ι) (j : κ) : Allowed a (A i j) := by
  have h' := h 1 (fun _ ↦ i) (fun _ ↦ j)
  rw [det_fin_one] at h'
  exact h'

theorem Alphabet.noTwo (h : Alphabet a A) (ha : a = 0 ∨ 3 ≤ a) : NoTwo A :=
  fun _ _ _ ↦ (h _ _ _).small ha

theorem small_equal (hd : m ∣ x-y) (h : |x| + |y| < m) : x = y := by
  have hb := abs_sub x y
  simp only [← Int.natCast_natAbs] at hb h
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

/-- Recognition by a congruence with ternary values. The entry hypothesis
is necessary even for matrices of order one. -/
theorem noTwo_of_congr (hm : 4 ≤ m) 
    (h : ∀ k (f : Fin k → ι) (g : Fin k → κ),
      ∃ c : ℤ, |c| ≤ 1 ∧ m ∣ (T.submatrix f g).det - c) :
    NoTwo T := by
  intro k f g he
  obtain ⟨c, hc, hd⟩ := h k f g
  have eq := small_equal hd (by omega)
  rw [eq] at he
  omega

theorem tu_of_congr (hm : 4 ≤ m) (ht : Ternary T)
    (h : ∀ k (f : Fin k → ι) (g : Fin k → κ),
      ∃ c : ℤ, |c| ≤ 1 ∧ m ∣ (T.submatrix f g).det - c) :
    TotallyUnimodular T :=
  (noTwo_of_congr hm h).tu ht

theorem tu_minor (h : TotallyUnimodular T) {k : ℕ} (f : Fin k → ι) (g : Fin k → κ) :
    |(T.submatrix f g).det| ≤ 1 :=
  (sign_iff_abs_le _).mp ((isTotallyUnimodular_iff _).mp h _ f g)

theorem tu_ternary (h : TotallyUnimodular T) : Ternary T :=
  fun i j ↦ (sign_iff_abs_le _).mp (h.apply i j)

/-- Evaluation of the line with values c and d at zero and minus one. -/
def atParam (a c d : ℤ) : ℤ := (a+1)*c - a*d

theorem ternary_cases (hx : |x| ≤ 1) : x = 0 ∨ x = 1 ∨ x = -1 := by have := abs_le.mp hx; omega

theorem allowed_atParam (a : ℤ) (hc : |c| ≤ 1) (hd : |d| ≤ 1) : Allowed a (atParam a c d) := by
  rcases ternary_cases hc with rfl | rfl | rfl <;>
    rcases ternary_cases hd with rfl | rfl | rfl <;>
    unfold Allowed atParam <;> simp only [← Int.natCast_natAbs] <;> omega

theorem Allowed.pair (h : Allowed a x) :
    ∃ c d, |c| ≤ 1 ∧ |d| ≤ 1 ∧ x = atParam a c d := by
  have hp : x = 0 ∨ x = 1 ∨ x = -1 ∨ x = a ∨ x = -a ∨ x = a+1 ∨ x = -(a+1) ∨
      x = 2*a+1 ∨ x = -(2*a+1) := by
    unfold Allowed at h
    simp only [← Int.natCast_natAbs] at h
    omega
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,by norm_num,by norm_num,by simp [atParam]⟩
  · exact ⟨1,1,by norm_num,by norm_num,by simp [atParam]⟩
  · exact ⟨-1,-1,by norm_num,by norm_num,by unfold atParam; ring⟩
  · exact ⟨0,-1,by norm_num,by norm_num,by simp [atParam]⟩
  · exact ⟨0,1,by norm_num,by norm_num,by simp [atParam]⟩
  · exact ⟨1,0,by norm_num,by norm_num,by simp [atParam]⟩
  · exact ⟨-1,0,by norm_num,by norm_num,by simp [atParam]⟩
  · exact ⟨1,-1,by norm_num,by norm_num,by unfold atParam; ring⟩
  · exact ⟨-1,1,by norm_num,by norm_num,by unfold atParam; ring⟩

/-- Evaluation of a matrix pencil with endpoints T and U. -/
def line (a : ℤ) (T U : Matrix ι κ ℤ) := T + a • (T-U)

theorem line_apply (a : ℤ) (i : ι) (j : κ) :
    line a T U i j = atParam a (T i j) (U i j) := by
  simp [line, atParam]
  ring

theorem line_sub (a : ℤ) {α β : Type} (f : α → ι) (g : β → κ) :
    (line a T U).submatrix f g = line a (T.submatrix f g) (U.submatrix f g) := rfl

theorem line_det [Fintype κ] (h : Cross (T-U)) (a : ℤ)
    {k : ℕ} (f : Fin k → ι) (g : Fin k → κ) :
    ((line a T U).submatrix f g).det =
      atParam a (T.submatrix f g).det (U.submatrix f g).det := by
  have he : (T-U).submatrix f g = T.submatrix f g - U.submatrix f g := rfl
  rw [line, h.det, slope, he, sub_sub_cancel]
  unfold atParam
  ring

theorem line_alphabet [Fintype κ] (ht : TotallyUnimodular T) (hu : TotallyUnimodular U)
    (h : Cross (T-U)) (a : ℤ) : Alphabet a (line a T U) := by
  intro k f g
  rw [line_det h]
  exact allowed_atParam _ (tu_minor ht f g) (tu_minor hu f g)

end GroupOptimization.Affine
