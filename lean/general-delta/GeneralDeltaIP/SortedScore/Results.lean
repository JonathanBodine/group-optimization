import GeneralDeltaIP.SortedScore.Uncross

/-! # Midpoints of doubled terminal heights

In the four sorted layers of the combined total, the two middle words
encode rounding to even on ties. The two outside words encode rounding
to odd. The pairing works simultaneously in all terminal coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix

@[simp] theorem evenHalf_neg (z : ℤ) : evenHalf (-z) = -evenHalf z := by
  unfold evenHalf
  omega

@[simp] theorem oddHalf_neg (z : ℤ) : oddHalf (-z) = -oddHalf z := by
  unfold oddHalf
  omega

theorem half_sum (z : ℤ) : evenHalf z + oddHalf z = z := by
  unfold evenHalf oddHalf
  omega

theorem round_half (z : ℤ) :
    |2 * evenHalf z - z| ≤ 1 ∧ |2 * oddHalf z - z| ≤ 1 ∧
      (z % 2 = 1 → evenHalf z % 2 = 0 ∧ oddHalf z % 2 = 1) := by
  simp only [abs_le,evenHalf,oddHalf]
  omega

theorem middle_low (h : Fin 3 → ℤ) : layer 2 (middle h) 0 = layer 4 h 1 := by
  ext i
  simp [layer,middle,evenHalf]
  omega

theorem middle_high (h : Fin 3 → ℤ) : layer 2 (middle h) 1 = layer 4 h 2 := by
  ext i
  simp [layer,middle,evenHalf]
  omega

theorem outer_low (h : Fin 3 → ℤ) : layer 2 (outer h) 0 = layer 4 h 0 := by
  ext i
  simp [layer,outer,oddHalf]
  omega

theorem outer_high (h : Fin 3 → ℤ) : layer 2 (outer h) 1 = layer 4 h 3 := by
  ext i
  simp [layer,outer,oddHalf]
  omega

namespace Site

variable {n k : ℕ} {D : Site n k} {h r : Fin 3 → ℤ} {x : Fin n → ℤ}

theorem doubleScore_attained (hh : D.doubled h) :
    ∃ x, D.total h 2 x ∧ D.w ⬝ᵥ x = D.doubleScore h := by
  have all : ∀ j, D.feasible (layer 2 h j) := by
    intro j
    fin_cases j
    · exact hh.1
    exact hh.2
  simpa only [doubleScore,Fin.sum_univ_two] using total_attained (by decide : 0 < 2) all

theorem total.doublePrice (hx : D.total h 2 x) (ok : D.Valid) :
    D.doubled h ∧ D.w ⬝ᵥ x ≤ D.doubleScore h := by
  obtain ⟨all,price⟩ := hx.price ok (by decide)
  exact ⟨⟨all 0,all 1⟩,by simpa only [doubleScore,Fin.sum_univ_two] using price⟩

theorem doubled_iff_total (ok : D.Valid) : D.doubled h ↔ ∃ x, D.total h 2 x := by
  constructor
  · intro hh
    obtain ⟨x,hx,_⟩ := doubleScore_attained hh
    exact ⟨x,hx⟩
  rintro ⟨x,hx⟩
  exact (hx.doublePrice ok).1

theorem midpoint (ok : D.Valid) (hh : D.doubled h) (hr : D.doubled r) :
    D.doubled (middle (h+r)) ∧ D.doubled (outer (h+r)) ∧
      D.doubleScore h + D.doubleScore r ≤ D.doubleScore (middle (h+r)) +
        D.doubleScore (outer (h+r)) := by
  obtain ⟨x,hx,px⟩ := doubleScore_attained hh
  obtain ⟨y,hy,py⟩ := doubleScore_attained hr
  have joint : D.total (h+r) 4 (x+y) := hx.add hy
  obtain ⟨all,price⟩ := joint.price ok (by decide)
  rw [doubled,doubled,← px,← py,← dotProduct_add,doubleScore,doubleScore,
    middle_low,middle_high,outer_low,outer_high]
  refine ⟨⟨all 1,all 2⟩,⟨all 0,all 3⟩,price.trans_eq ?_⟩
  rw [Fin.sum_univ_four]
  abel

end Site

theorem sortedScore : SortedScore :=
  fun ok ↦ ⟨Site.supermodular ok,Site.midpoint ok⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
