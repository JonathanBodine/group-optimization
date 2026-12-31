import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.Saturation.Regular

/-! # The bordered chart

The residual row is first. The old labels have a unit full minor, even
though their matrix need not be in chart form. Adding the marker at that
row gives an identity block. Expansion on the marker reduces the remaining
full minors to private minors.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Augment

open Matrix Module Saturation Cap GroupConstrainedIP.MinorBounds

variable {ι : Type} {n : ℕ} {A : Matrix (Fin n) ι ℤ} {w : ι → ℤ} {J : Fin n → ι}

def stack (w : ι → ℤ) (A : Matrix (Fin n) ι ℤ) : Matrix (Fin (n+1)) ι ℤ :=
  Matrix.of (Fin.cons w A.row)

def marked (w : ι → ℤ) (A : Matrix (Fin n) ι ℤ) :
    Matrix (Fin (n+1)) (ι ⊕ Unit) ℤ :=
  Matrix.of fun i => Sum.elim (stack w A i) (fun _ => if i = 0 then 1 else 0)

@[simp] theorem stack_zero (w : ι → ℤ) (A : Matrix (Fin n) ι ℤ) (j : ι) :
    stack w A 0 j = w j := by simp [stack]

@[simp] theorem stack_succ (w : ι → ℤ) (A : Matrix (Fin n) ι ℤ) (i : Fin n) (j : ι) :
    stack w A i.succ j = A i j := by simp [stack]

private theorem entry (hJ : A.submatrix id J = 1) (i j : Fin n) :
    A i (J j) = if i = j then 1 else 0 := by
  simpa [Matrix.one_apply] using congrArg (fun M => M i j) hJ

theorem stack_unit (hJ : A.submatrix id J = 1) {e : ι} (he : w e = 1)
    (hw : ∀ i, w (J i) = 0) : magnitude (stack w A) (Fin.cons e J) = 1 := by
  rw [magnitude, det_succ_row_zero, Finset.sum_eq_single 0]
  · have h : ((stack w A).submatrix id (Fin.cons e J)).submatrix Fin.succ
        (0 : Fin (n+1)).succAbove = A.submatrix id J := by
      ext i j
      simp
    rw [h, hJ]
    simp [he]
  · intro i _ hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ j => simp [hw]
  · simp

theorem stack_presents [Fintype ι] {S P : Submodule ℚ (ι → ℚ)} (hA : Presents A S)
    (h : S ≤ P) (hw : (fun i => (w i : ℚ)) ∈ P)
    (hd : finrank ℚ P = finrank ℚ S + 1) {K : Fin (n+1) → ι}
    (hu : magnitude (stack w A) K = 1) : Presents (stack w A) P := by
  have hi : LinearIndependent ℚ ((stack w A).map (Int.castRingHom ℚ)).row := by
    apply (independent_iff_square ((stack w A).map (Int.castRingHom ℚ))ᵀ).mpr
    refine ⟨K, ?_⟩
    rw [← transpose_submatrix, det_transpose]
    have hn : (((stack w A).submatrix id K).det : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (show magnitude (stack w A) K ≠ 0 by omega))
    rw [Int.cast_det] at hn
    exact hn
  refine ⟨hi, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero =>
      change (fun j => ((stack w A 0 j : ℤ) : ℚ)) ∈ P
      simpa only [stack_zero] using hw
    | succ i =>
      apply h
      rw [← hA.2]
      change (fun j => ((stack w A i.succ j : ℤ) : ℚ)) ∈ rowSpace A
      simp only [stack_succ]
      exact Submodule.subset_span ⟨i, rfl⟩
  · rw [rowSpace, finrank_span_eq_card hi, Fintype.card_fin, hd, hA.dim]

theorem full_bound [Fintype ι] {L : Submodule ℚ (ι → ℚ)} (hA : Presents A L)
    (hl : AtMost L 1) (hu : magnitude A J = 1) (I : Fin n → ι) : magnitude A I ≤ 1 := by
  have hc : content A = 1 := Nat.eq_one_of_dvd_one (hu ▸ content_dvd A J)
  simpa [normalized, hc] using hA.atMost_iff.mp hl I

private theorem avoids_marker {r : ℕ} {f : Fin r → ι ⊕ Unit}
    (h : ∀ i, f i ≠ .inr ()) : ∃ g : Fin r → ι, ∀ i, f i = .inl (g i) := by
  have hx (i) : ∃ j, f i = .inl j := by
    cases he : f i with
    | inl j => exact ⟨j, rfl⟩
    | inr u => exact False.elim (h i he)
  exact Classical.axiomOfChoice hx

theorem marked_bound (hs : ∀ I, magnitude A I ≤ 1)
    (hp : ∀ I, magnitude (stack w A) I ≤ 1) (I : Fin (n+1) → ι ⊕ Unit) :
    magnitude (marked w A) I ≤ 1 := by
  by_cases hz : magnitude (marked w A) I = 0
  · omega
  have hinj := injective_of_magnitude_ne_zero hz
  by_cases h : ∃ i, I i = .inr ()
  · obtain ⟨i, hi⟩ := h
    obtain ⟨g, hg⟩ := avoids_marker (f := I ∘ i.succAbove)
      (fun j hj => i.succAbove_ne j (hinj (hj.trans hi.symm)))
    have hm : ((marked w A).submatrix id I).submatrix (0 : Fin (n+1)).succAbove
        i.succAbove = A.submatrix id g := by
      ext k j
      have hj : I (i.succAbove j) = .inl (g j) := hg j
      simp [marked, hj]
    rw [magnitude, det_succ_column _ i, Finset.sum_eq_single 0]
    · rw [hm]
      simpa [marked, hi, Int.natAbs_mul, Int.natAbs_pow, magnitude] using hs g
    · intro j _ hj
      simp [marked, hi, hj]
    · simp
  · obtain ⟨g, hg⟩ := avoids_marker (not_exists.mp h)
    have hm : (marked w A).submatrix id I = (stack w A).submatrix id g := by
      ext i j
      simp [marked, hg]
    rw [magnitude, hm]
    exact hp g

theorem marked_tu (hJ : A.submatrix id J = 1) (hw : ∀ i, w (J i) = 0)
    (hs : ∀ I, magnitude A I ≤ 1) (hp : ∀ I, magnitude (stack w A) I ≤ 1) :
    (marked w A).IsTotallyUnimodular := by
  let K : Fin (n+1) → ι ⊕ Unit := Fin.cons (.inr ()) (Sum.inl ∘ J)
  have hk : (marked w A).submatrix id K = 1 := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [marked, K, Matrix.one_apply, hw, entry hJ, Ne.symm (Fin.succ_ne_zero _)]
  apply isTotallyUnimodular_of_identity hk
  intro I
  have hu := marked_bound hs hp I
  unfold magnitude at hu
  generalize ((marked w A).submatrix id I).det = z at *
  have hz : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨-1, rfl⟩

end GroupOptimization.GeneralDeltaIP.Augment
