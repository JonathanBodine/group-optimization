import GroupOptimization.Affine.Cramer
import GroupOptimization.Affine.Ternary
import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# Determinants extending a fixed row set

Paper II, Lemma 15.3. To bound a minor containing the new row, solve
two systems on that minor. Their Cramer columns are old minors and
bordered minors respectively. If all selected multipliers are zero,
extend by one original row with a nonzero multiplier instead.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra IP

theorem minorBound_pos {ι κ : Type} {T : Matrix ι κ ℤ} {B : ℕ}
    (h : AllMinors T B) : 1 ≤ B := by
  have hl := h 0 Fin.elim0 Fin.elim0
  rwa [det_fin_zero, Int.natAbs_one] at hl


variable {ι κ : Type} {k B C : ℕ} {T : Matrix ι κ ℤ} {u : ι → ℤ} {v : κ → ℤ} {s : ℤ}

/-- The two minor bounds in Lemma 15.3. -/
structure Bounds (T : Matrix ι κ ℤ) (u : ι → ℤ) (v : κ → ℤ) (s : ℤ) (B C : ℕ) : Prop where
  minors : AllMinors T B
  shifted : ∀ k (f : Fin k → ι) (g : Fin k → κ),
    |s * (T.submatrix f g).det -
      slope (T.submatrix f g) (vecMulVec (u ∘ f) (v ∘ g))| ≤ (C : ℤ)

/-- Place the new row first in a selected square. -/
def prefixRow (T : Matrix ι κ ℤ) (v : κ → ℤ) (f : Fin k → ι) (g : Fin (k+1) → κ) :
    Mat ℤ (k+1) (k+1) := of (Fin.cons (v ∘ g) (fun i j ↦ T (f i) (g j)))

@[simp] theorem atHead_zero_succ (i : Fin k) :
    atHead (0 : Fin (k+1)) (.inr i) = i.succ := by
  have h : finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k)) (.inl (0:Fin 1)) = 0 := rfl
  simp only [atHead,h,Equiv.swap_self,Equiv.trans_apply,Equiv.refl_apply]
  apply Fin.ext
  simp

theorem cramer_frame (T : Matrix ι κ ℤ) (u : ι → ℤ) (v : κ → ℤ) (s : ℤ)
    (f : Fin k → ι) (g : Fin (k+1) → κ) (r : Fin (k+1)) :
    |(prefixRow T v f g).cramer (Fin.cons s (u ∘ f)) r| =
      let l := g ∘ atHead r ∘ Sum.inr
      |(frame (T.submatrix f l) (u ∘ f) (v ∘ l) s).det| := by
  let l : Fin k → κ := g ∘ atHead r ∘ Sum.inr
  have hn (j : Fin k) : atHead r (.inr j) ≠ r := by
    intro he
    exact Sum.inr_ne_inl (atHead r |>.injective (he.trans (atHead_head r 0).symm))
  have ht :
      ((prefixRow T v f g).updateCol r (Fin.cons s (u ∘ f))).submatrix (atHead 0) (atHead r) =
      frame (T.submatrix f l) (u ∘ f) (v ∘ l) s := by
    ext (i | i) (j | j) <;> simp [hn, frame, fromBlocks, prefixRow, l]
  rw [cramer_apply, ← abs_det_submatrix_equiv_equiv (atHead 0) (atHead r), ht]

theorem Bounds.cramer (h : Bounds T u v s B C) (f : Fin k → ι) (g : Fin (k+1) → κ)
    (hf : ∃ i, u (f i) ≠ 0) : |(prefixRow T v f g).det| ≤ 2 * (B : ℤ) * C := by
  obtain ⟨i,hi⟩ := hf
  refine cramer_bound _ (Fin.cons 1 ((0 : ι → ℤ) ∘ f)) (Fin.cons s (u ∘ f))
    (x := 0) (y := i.succ) ?_ (B := B) (C := C) ?_ ?_
  · simpa using hi
  · intro j
    rw [cramer_frame]
    dsimp only
    rw [det_frame]
    have he : ((0 : ι → ℤ) ∘ f) = 0 := rfl
    simp only [he, slope, zero_vecMulVec, sub_zero, sub_self, one_mul]
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (h.minors k _ _)
  · intro j
    rw [cramer_frame]
    dsimp only
    rw [det_frame]
    exact h.shifted k _ _

/-- When the selected rows have zero multiplier, the slope of the
extended minor is a multiple of the requested minor. -/
theorem slope_single (T : Matrix ι κ ℤ) (u : ι → ℤ) (v : κ → ℤ)
    (f : Fin k → ι) (g : Fin (k+1) → κ) (hf : ∀ i, u (f i) = 0) (i : ι) :
    slope (T.submatrix (Fin.cons i f) g) (vecMulVec (u ∘ Fin.cons i f) (v ∘ g)) =
      u i * (prefixRow T v f g).det := by
  let M := T.submatrix (Fin.cons i f) g
  have e : M - vecMulVec (u ∘ Fin.cons i f) (v ∘ g) =
      M.updateRow 0 (M 0 + (-u i) • (v ∘ g)) := by
    ext r j
    cases r using Fin.cases with
    | zero => simp [M, vecMulVec, sub_eq_add_neg]
    | succ r => simp [M, vecMulVec, hf]
  have h : M.updateRow 0 (v ∘ g) = prefixRow T v f g := by
    ext r j
    cases r using Fin.cases <;> simp [M, prefixRow]
  rw [slope, e, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, h]
  dsimp only [M]
  ring

theorem Bounds.prefixed (h : Bounds T u v s B C) (hu : u ≠ 0)
    (hs : |s| ≤ 1) (hc : 1 ≤ C) (f : Fin k → ι) (g : Fin (k+1) → κ) :
    |(prefixRow T v f g).det| ≤ 2 * (B : ℤ) * C := by
  by_cases hf : ∃ i, u (f i) ≠ 0
  · exact h.cramer f g hf
  push Not at hf
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  have ht := h.shifted _ (Fin.cons i f) g
  rw [slope_single _ _ _ _ _ hf] at ht
  let z := s * (T.submatrix (Fin.cons i f) g).det
  have hb : |z| ≤ (B : ℤ) := by
    unfold z
    rw [abs_mul]
    have he := h.minors _ (Fin.cons i f) g
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans
      (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr he)
  let d := (prefixRow T v f g).det
  have hB : (1 : ℤ) ≤ B := by exact_mod_cast minorBound_pos h.minors
  have hC : (1 : ℤ) ≤ C := by exact_mod_cast hc
  calc
    |d| ≤ |u i * d| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (Int.add_one_le_of_lt (abs_pos.mpr hi))
    _ = |z - (z - u i * d)| := by rw [sub_sub_cancel]
    _ ≤ (B : ℤ) + C := (abs_sub _ _).trans (add_le_add hb ht)
    _ ≤ _ := by nlinarith

end GroupOptimization.Affine
