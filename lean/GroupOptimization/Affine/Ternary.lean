import GroupOptimization.Affine.Basic

/-!
# A ternary obstruction to total unimodularity

Claims I.A and I.B. Keep the pivot row and column as zeros.
Each minor after a unit pivot is, up to sign, an old minor with the
pivot row and column adjoined. Thus a ternary matrix without a minor
of magnitude two stays ternary under the pivots.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra

variable {ι κ α : Type} {T : Matrix ι κ ℤ}

/-- All entries are signs or zero. -/
def Ternary (T : Matrix ι κ ℤ) : Prop := ∀ i j, |T i j| ≤ 1

/-- No minor of magnitude precisely two. -/
def NoTwo (T : Matrix ι κ ℤ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → ι) (g : Fin k → κ), |(T.submatrix f g).det| ≠ 2

theorem NoTwo.finite (h : NoTwo T) [Fintype α] [DecidableEq α] (f : α → ι) (g : α → κ) :
    |(T.submatrix f g).det| ≠ 2 := by
  rw [← det_submatrix_equiv_self (Fintype.equivFin α).symm, submatrix_submatrix]
  exact h _ _ _

/-- At a signed unit the bordered determinant gives the usual pivot. -/
theorem det_frame_unit [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (u v : α → ℤ) {s : ℤ} (hs : |s| = 1) :
    (frame M u v s).det = s * (M + (-s) • vecMulVec u v).det := by
  rw [det_frame, det_outer]
  rcases eq_or_eq_neg_of_abs_eq hs with h | h <;> rw [h] <;> ring

/-- Eliminate at the named entry. -/
def clearAt (T : Matrix ι κ ℤ) (i : ι) (j : κ) : Matrix ι κ ℤ :=
  T + (-T i j) • vecMulVec (T.col j) (T i)

theorem abs_det_clearAt [Fintype α] [DecidableEq α] {i : ι} {j : κ}
    (h : |T i j| = 1) (f : α → ι) (g : α → κ) :
    |(T.submatrix (Sum.elim (fun _ : Fin 1 ↦ i) f) (Sum.elim (fun _ ↦ j) g)).det| =
      |((clearAt T i j).submatrix f g).det| := by
  have e : T.submatrix (Sum.elim (fun _ : Fin 1 ↦ i) f) (Sum.elim (fun _ ↦ j) g) =
      frame (T.submatrix f g) (T.col j ∘ f) (T i ∘ g) (T i j) := by
    ext (a | a) (b | b) <;> rfl
  rw [e, det_frame_unit _ _ _ h, abs_mul, h, one_mul]
  rfl

theorem NoTwo.clear (ht : NoTwo T) {i : ι} {j : κ} (h : |T i j| = 1) :
    NoTwo (clearAt T i j) := by
  intro k f g
  rw [← abs_det_clearAt h]
  exact ht.finite _ _

theorem Ternary.clear (ht : Ternary T) (hn : NoTwo T) {i : ι} {j : κ} (h : |T i j| = 1) :
    Ternary (clearAt T i j) := by
  intro x y
  have tab : |clearAt T i j x y| ≠ 2 := by
    have he := hn.clear h 1 (fun _ ↦ x) (fun _ ↦ y)
    rw [det_fin_one] at he
    exact he
  have bound : |clearAt T i j x y| ≤ 2 := by
    change |T x y + -T i j * (T x j * T i y)| ≤ 2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, h, one_mul, abs_mul]
    have he := mul_le_mul (ht x j) (ht i y) (abs_nonneg _) (by norm_num)
    exact add_le_add (ht x y) (by simpa using he)
  omega

/-- Relabel to put a chosen index first. -/
def atHead {k : ℕ} (i : Fin (k+1)) : Fin 1 ⊕ Fin k ≃ Fin (k+1) :=
  let e := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
  e.trans (Equiv.swap (e (.inl 0)) i)

@[simp] theorem atHead_head {k : ℕ} (i : Fin (k+1)) (j : Fin 1) :
    atHead i (.inl j) = i := by
  rw [Subsingleton.elim j 0]
  simp [atHead]

theorem NoTwo.minors (hn : NoTwo T) (ht : Ternary T)
    (k : ℕ) (f : Fin k → ι) (g : Fin k → κ) : |(T.submatrix f g).det| ≤ 1 := by
  induction k generalizing T with
  | zero => simp
  | succ k ih =>
    by_cases h : (T.submatrix f g).det = 0
    · simp [h]
    obtain ⟨a, ha⟩ : ∃ a, T (f a) (g 0) ≠ 0 :=
      by_contra fun hf ↦ h (det_eq_zero_of_column_eq_zero 0 fun i ↦
        by_contra fun hi ↦ hf ⟨i, hi⟩)
    have hu : |T (f a) (g 0)| = 1 :=
      le_antisymm (ht _ _) (Int.add_one_le_of_lt (abs_pos.mpr ha))
    let F : Fin k → ι := fun i ↦ f (atHead a (.inr i))
    let G : Fin k → κ := fun j ↦ g (atHead 0 (.inr j))
    have he : (T.submatrix f g).submatrix (atHead a) (atHead 0) =
        T.submatrix (Sum.elim (fun _ : Fin 1 ↦ f a) F) (Sum.elim (fun _ ↦ g 0) G) := by
      ext (i | i) (j | j) <;> simp [F, G]
    rw [← abs_det_submatrix_equiv_equiv (atHead a) (atHead 0), he, abs_det_clearAt hu]
    exact ih (hn.clear hu) (ht.clear hn hu) _ _

/-- A ternary matrix fails total unimodularity only if a two occurs. -/
theorem NoTwo.tu (hn : NoTwo T) (ht : Ternary T) : TotallyUnimodular T := by
  intro k f g _ _
  exact (sign_iff_abs_le _).mpr (hn.minors ht k f g)

end GroupOptimization.Affine
