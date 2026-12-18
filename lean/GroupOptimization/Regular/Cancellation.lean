import GroupOptimization.Regular.Blocks

/-!
# Propagating ratios along a support path

In a TU matrix, balanced column signs cancel exactly on every row with
two hits. A matching rational null vector propagates across the same
row. These are the local ingredients for the scaling test of Paper II,
Lemma 12.1. Compare Polyhedra's argument for uniqueness of signing.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix Finset
open scoped Classical

variable {p n : ℕ} {M : Mat ℚ p n} {T : Mat ℤ p n} {a : Vec ℚ p} {b : Vec ℚ n}

/-- Every set of rows killed by a nonzero integral vector for T can be
killed by a nonzero rational vector for M with no increase in support. -/
def LiftsZeros (T : Mat ℤ p n) (M : Mat ℚ p n) : Prop :=
  ∀ z : Vec ℤ n, z ≠ 0 → ∃ w : Vec ℚ n, w ≠ 0 ∧
    (∀ j, z j = 0 → w j = 0) ∧ ∀ i, (T *ᵥ z) i = 0 → (M *ᵥ w) i = 0

/-- A pair of compatible normalized representations, before finding scales. -/
structure Compatible (T : Mat ℤ p n) (M : Mat ℚ p n) : Prop where
  tu : TotallyUnimodular T
  pattern : ∀ i j, T i j = 0 ↔ M i j = 0
  lift : LiftsZeros T M

/-- Balanced signs extended by zero off a selected set of columns. -/
theorem signs_on (ht : TotallyUnimodular T) (s : Finset (Fin n)) :
    ∃ z : Vec ℤ n, (∀ j ∈ s, |z j| = 1) ∧ (∀ j ∉ s, z j = 0) ∧
      ∀ i, Ternary ((T *ᵥ z) i) := by
  obtain ⟨P, hp, he⟩ := (ghouilaHouri p n T).1.mp ht s
  let z : Vec ℤ n := fun j ↦ (if j ∈ P then 1 else 0) - if j ∈ s \ P then 1 else 0
  refine ⟨z, fun j hj ↦ ?_, fun j hj ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : j ∈ P <;> simp [z, h, hj]
  · have h : j ∉ P := fun h ↦ hj (hp h)
    simp [z, h, hj]
  · simpa only [Matrix.mulVec, dotProduct, z, mul_sub, mul_ite, mul_one, mul_zero,
      sum_sub_distrib, sum_ite_mem, univ_inter] using he i

private theorem two_terms {R : Type} [CommRing R] {A : Mat R p n} {v : Vec R n}
    {x y : Fin n} (i : Fin p) (hne : x ≠ y) (hz : ∀ j, j ≠ x → j ≠ y → A i j * v j = 0) :
    (A *ᵥ v) i = A i x * v x + A i y * v y := by
  rw [Matrix.mulVec, dotProduct, ← sum_subset (subset_univ ({x,y} : Finset _))]
  · simp [hne]
  · intro j _ hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact hz j hj.1 hj.2

/-- Two hits of the same row cancel in both a balanced sign vector and
a vector witnessing the lift of its zero rows. -/
theorem pair_cancel (h : Compatible T M) {z : Vec ℤ n} {w : Vec ℚ n}
    (hbal : ∀ i, Ternary ((T *ᵥ z) i)) (hw : ∀ j, z j = 0 → w j = 0)
    (hlift : ∀ i, (T *ᵥ z) i = 0 → (M *ᵥ w) i = 0)
    {i : Fin p} {x y : Fin n} (hne : x ≠ y) (hx : T i x ≠ 0) (hy : T i y ≠ 0)
    (hzx : |z x| = 1) (hzy : |z y| = 1)
    (hz : ∀ j, j ≠ x → j ≠ y → z j ≠ 0 → T i j = 0) :
    (T i x : ℚ) * z x + (T i y : ℚ) * z y = 0 ∧ M i x * w x + M i y * w y = 0 := by
  have ht : (T *ᵥ z) i = T i x * z x + T i y * z y := by
    refine two_terms i hne (fun j hj hk ↦ ?_)
    by_cases h' : z j = 0
    · simp [h']
    simp [hz j hj hk h']
  have hm : (M *ᵥ w) i = M i x * w x + M i y * w y := by
    refine two_terms i hne (fun j hj hk ↦ ?_)
    by_cases h' : z j = 0
    · simp [hw j h']
    simp [(h.pattern ..).mp (hz j hj hk h')]
  have hs (j : Fin n) (hj : T i j ≠ 0) (hzj : |z j| = 1) : |T i j * z j| = 1 := by
    rw [abs_mul, hzj, mul_one]
    exact_mod_cast tu_entry h.tu i j hj
  have h₁ := hs x hx hzx
  have h₂ := hs y hy hzy
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at h₁ h₂
  have h₃ := hbal i
  unfold Ternary at h₃
  have hzero : (T *ᵥ z) i = 0 := by omega
  refine ⟨?_, hm.symm.trans (hlift i hzero)⟩
  exact_mod_cast ht.symm.trans hzero

/-- The ratio imposed by the new row at a nonzero entry. -/
def ratio (M : Mat ℚ p n) (T : Mat ℤ p n) (b : Vec ℚ n) (i : Fin p) (x : Fin n) : ℚ :=
  M i x * b x / T i x

theorem propagate {i : Fin p} {x y : Fin n} {z : Vec ℤ n} {w : Vec ℚ n} {d : ℚ}
    (hs : ∀ j, M i j * b j = a i * T i j)
    (hy : M i y ≠ 0)
    (hc : (T i x : ℚ) * z x + (T i y : ℚ) * z y = 0 ∧ M i x * w x + M i y * w y = 0)
    (hw : w x = d * (b x * z x)) : w y = d * (b y * z y) := by
  apply mul_left_cancel₀ hy
  rw [hw] at hc
  linear_combination hc.2 - d * a i * hc.1 - d * (z x : ℚ) * hs x - d * (z y : ℚ) * hs y

theorem equal_ratio {i : Fin p} {x y : Fin n} {z : Vec ℤ n} {w : Vec ℚ n} {d : ℚ}
    (hx : T i x ≠ 0) (hy : T i y ≠ 0) (hzy : z y ≠ 0) (hd : d ≠ 0)
    (hc : (T i x : ℚ) * z x + (T i y : ℚ) * z y = 0 ∧ M i x * w x + M i y * w y = 0)
    (hwx : w x = d * (b x * z x)) (hwy : w y = d * (b y * z y)) :
    ratio M T b i x = ratio M T b i y := by
  unfold ratio
  rw [div_eq_div_iff (Int.cast_ne_zero.mpr hx) (Int.cast_ne_zero.mpr hy)]
  apply mul_right_cancel₀ (mul_ne_zero hd (Int.cast_ne_zero.mpr hzy : (z y : ℚ) ≠ 0))
  rw [hwx, hwy] at hc
  linear_combination d * M i x * b x * hc.1 - (T i x : ℚ) * hc.2

end GroupOptimization.Regular
