import TrimodularIP.Representatives.Shift

/-!
# Corner shifts, Appendix B.2, Step 2

Use four choices of three corners, then the two axis tests. No uniqueness
of copies is assumed. Every argument applies to an arbitrary choice of
one copy per participating row.
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Representatives.Fiber

open Matrix Finset Function Circuits Sites

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b : κ} {R : Triple →ₗ[ℝ] (ι → ℝ)}
  {q h : ι → ℤ} {A B C D l : ℤ}
  (w : Fiber V F a b R q h)
  (hA : Shift R q (fun t ↦ t 2) A)
  (hB : Shift R q (fun t ↦ t 2 + t 0) B)
  (hC : Shift R q (fun t ↦ t 2 + t 1) C)
  (hD : Shift R q (fun t ↦ t 2 + t 0 + t 1) D)

private theorem triple_zero {t : Triple} (h₀ : t 0 = 0) (h₁ : t 1 = 0) (h₂ : t 2 = 0) :
    t = 0 := by ext i; fin_cases i <;> assumption

include w hA hB hC hD

/-- The affine square identity holds for every choice of copies. -/
theorem affine : A + D = B + C := by
  have hc0 := w.base hA hB hC (A - B) (A - C) (-A)
    (by simp) (by simp; ring) (by simp; ring)
    (by intro t h₀ h₁ h₂; apply triple_zero <;> linarith only [h₀, h₁, h₂])
  have h0 := (w.bound _ _ _ hc0).1
  have hc1 := w.base hA hB hD (A - B) (B - D) (-A)
    (by simp) (by simp; ring) (by simp; ring)
    (by intro t h₀ h₁ h₂; apply triple_zero <;> linarith only [h₀, h₁, h₂])
  have h1 := (w.bound _ _ _ hc1).1
  have hc2 := w.base hA hC hD (C - D) (A - C) (-A)
    (by simp) (by simp; ring) (by simp; ring)
    (by intro t h₀ h₁ h₂; apply triple_zero <;> linarith only [h₀, h₁, h₂])
  have h2 := (w.bound _ _ _ hc2).1
  have hc3 := w.base hB hC hD (C - D) (B - D) (D - B - C)
    (by simp) (by simp; ring) (by simp; ring)
    (by intro t h₀ h₁ h₂; apply triple_zero <;> linarith only [h₀, h₁, h₂])
  have h3 := (w.bound _ _ _ hc3).1
  omega

theorem axis0 (hL : Shift R q (fun t ↦ t 0) l) : A - B + l = 0 := by
  have he : (A : ℝ) + D = B + C := by exact_mod_cast w.affine hA hB hC hD
  have hc0 := w.base hL hA hC (-l) (A - C) (-A)
    (by simp) (by simp) (by simp; ring)
    (by intro t h₀ h₁ h₂; apply triple_zero <;> linarith only [h₀, h₁, h₂])
  have hc1 := w.base hL hB hD (-l) (A - C) (l - B)
    (by simp) (by simp; ring) (by simp; linarith)
    (by intro t h₀ h₁ h₂; apply triple_zero <;> linarith only [h₀, h₁, h₂])
  have := w.uniqueHeight hc0 hc1
  omega

theorem axis1 (hL : Shift R q (fun t ↦ t 1) l) : A - C + l = 0 := by
  have he : (A : ℝ) + D = B + C := by exact_mod_cast w.affine hA hB hC hD
  have hc0 := w.base hL hA hB (A - B) (-l) (-A)
    (by simp) (by simp) (by simp; ring)
    (by intro t h₀ h₁ h₂; apply triple_zero <;> linarith only [h₀, h₁, h₂])
  have hc1 := w.base hL hC hD (A - B) (-l) (l - C)
    (by simp) (by simp; ring) (by simp; linarith)
    (by intro t h₀ h₁ h₂; apply triple_zero <;> linarith only [h₀, h₁, h₂])
  have := w.uniqueHeight hc0 hc1
  omega


omit hA hB hC hD in
/-- A charged projected circuit would admit a zero extension. The proof
also controls every repeated corner and axis row individually. -/
theorem zeroExtension : realVec (hide (rowSupport R) q) ∈ V := by
  obtain ⟨A, hA⟩ := w.square.shift q w.square.corner00
  obtain ⟨B, hB⟩ := w.square.shift q w.square.corner10
  obtain ⟨C, hC⟩ := w.square.shift q w.square.corner01
  obtain ⟨D, hD⟩ := w.square.shift q w.square.corner11
  have he := w.affine hA hB hC hD
  have eq : hide (rowSupport R) q = q + point R (A - B) (A - C) (-A) := by
    ext i
    by_cases hi : i ∈ rowSupport R
    · rw [hide_of_mem _ hi, eq_comm]
      rcases w.square.rows i with hz|h₀|h₁|h₂|h₃|h₄|h₅
      · obtain ⟨t, ht⟩ := hi
        exact False.elim (ht (hz t))
      · obtain ⟨l, hl⟩ := w.square.shiftAt q h₀
        have hx := w.axis0 hA hB hC hD ⟨i, hl⟩
        exact hl.2 _ _ _ (by simpa using (show ((A : ℝ) - B) + l = 0 by exact_mod_cast hx))
      · obtain ⟨l, hl⟩ := w.square.shiftAt q h₁
        have hx := w.axis1 hA hB hC hD ⟨i, hl⟩
        exact hl.2 _ _ _ (by simpa using (show ((A : ℝ) - C) + l = 0 by exact_mod_cast hx))
      · obtain ⟨l, hl⟩ := w.square.shiftAt q h₂
        have hx := w.affine ⟨i, hl⟩ hB hC hD
        have : l = A := by omega
        exact hl.2 _ _ _ (by simp [this])
      · obtain ⟨l, hl⟩ := w.square.shiftAt q h₃
        have hx := w.affine hA ⟨i, hl⟩ hC hD
        have : l = B := by omega
        exact hl.2 _ _ _ (by simp [this]; ring)
      · obtain ⟨l, hl⟩ := w.square.shiftAt q h₄
        have hx := w.affine hA hB ⟨i, hl⟩ hD
        have : l = C := by omega
        exact hl.2 _ _ _ (by simp [this]; ring)
      · obtain ⟨l, hl⟩ := w.square.shiftAt q h₅
        have hx := w.affine hA hB hC ⟨i, hl⟩
        have hx' : (A : ℝ) + l = B + C := by exact_mod_cast hx
        exact hl.2 _ _ _ (by simp; linarith)
    · have he' : point R (A - B) (A - C) (-A) i = 0 := by
        by_contra hn
        exact hi (w.square.point_support _ _ _ hn)
      simp [hi, he']
  rw [eq, real_add]
  exact V.add_mem w.mem (w.square.point_mem _ _ _)

end GroupOptimization.TrimodularIP.Representatives.Fiber
