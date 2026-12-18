import GroupOptimization.Affine.Border
import GroupOptimization.Affine.Rank

/-!
# Minors after adjoining one row

Paper II, Lemma 15.3. We do not need to pad with identity rows.
Use the two Cramer vectors on the actual minor and handle a zero
restriction of the multiplier separately.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra IP

variable {ι κ α : Type} {B C : ℕ} {T : Matrix ι κ ℤ} {u : ι → ℤ} {v : κ → ℤ} {s : ℤ}

/-- The adjoined row can be placed anywhere or repeated. -/
theorem Bounds.extend (h : Bounds T u v s B C) (hu : u ≠ 0)
    (hs : |s| ≤ 1) (hc : 1 ≤ C) {A : Matrix α κ ℤ}
    (ha : ∀ i, (∃ j, A i = T j) ∨ A i = v) : AllMinors A (2 * B * C) := by
  have hb := minorBound_pos h.minors
  have hle : B ≤ 2 * B * C := by nlinarith
  intro k f g
  by_cases ho : ∀ i, ∃ j, A (f i) = T j
  · choose l hl using ho
    have he : A.submatrix f g = T.submatrix l g := Matrix.ext fun i j ↦ congrFun (hl i) _
    rw [he]
    exact (h.minors k l g).trans hle
  obtain ⟨i,hi⟩ := not_forall.mp ho
  have hv := (ha (f i)).resolve_left hi
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    by_cases hz : (A.submatrix f g).det = 0
    · simp [hz]
    let e := Equiv.swap (0 : Fin (k+1)) i
    have he : e 0 = i := by simp [e]
    have hv' : A (f (e 0)) = v := by rw [he,hv]
    have hl (j : Fin k) : ∃ r, A (f (e j.succ)) = T r := by
      refine (ha _).resolve_right fun hq ↦ hz (det_zero_of_row_eq (i := e j.succ) (j := i) ?_ ?_)
      · rw [← he]
        exact e.injective.ne (Fin.succ_ne_zero _)
      · exact funext fun z ↦ congrFun (hq.trans hv.symm) _
    choose l hL using hl
    have eq : (A.submatrix f g).submatrix e (Equiv.refl _) = prefixRow T v l g := by
      ext x y
      cases x using Fin.cases with
      | zero => simpa [prefixRow] using congrFun hv' (g y)
      | succ x => simpa [prefixRow] using congrFun (hL x) (g y)
    have ht := h.prefixed hu hs hc l g
    rw [← eq, abs_det_submatrix_equiv_equiv, ← Int.natCast_natAbs] at ht
    exact_mod_cast ht

/-- The ordinary vertical concatenation in the manuscript. -/
def stack (T : Matrix ι κ ℤ) (v : κ → ℤ) : Matrix (ι ⊕ Fin 1) κ ℤ :=
  T.fromRows (of fun _ ↦ v)

/-- Paper II, Lemma 15.3. In the hypotheses, slope is the affine
coefficient by det_outer. -/
theorem two_rows (h : Bounds T u v s B C) (hu : u ≠ 0) (hs : |s| ≤ 1) (hc : 1 ≤ C) :
    AllMinors (stack T v) (2 * B * C) := by
  refine h.extend hu hs hc ?_
  rintro (i | i)
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr rfl

end GroupOptimization.Affine
