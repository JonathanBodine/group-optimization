import GeneralDeltaChallenges.Ports

/-!
# Sign tests for a three-entry trace

A nonzero balanced ternary triple has a positive entry and a negative
entry. If two allowed witnesses supply those entries separately, they
are either the requested triple or two triples adding to it.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}


def Balanced (t : Transfer) : Prop := t 0 + t 1 + t 2 = 0

theorem balanced_read (D : Ports I a n) (x : Fin a → ℤ) (i : I) :
    Balanced (D.read x i) := by
  unfold Balanced Ports.read
  cases D.slot i with
  | empty => simp [Slot.trace]
  | single e => simp [Slot.trace]
  | triple f =>
    change x (f 0) - x (f 2) + (x (f 1) - x (f 0)) + (x (f 2) - x (f 1)) = 0
    ring

private theorem indices {t : Transfer} (bt : Balanced t) (ht : Tiny t) (ne : t ≠ 0) :
    ∃ i j : Fin 3, i ≠ j ∧ t i = 1 ∧ t j = -1 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp ne
  change t l ≠ 0 at hl
  have h0 := abs_le.mp (ht 0)
  have h1 := abs_le.mp (ht 1)
  have h2 := abs_le.mp (ht 2)
  have some : t 0 ≠ 0 ∨ t 1 ≠ 0 ∨ t 2 ≠ 0 := by
    fin_cases l <;> simp_all
  unfold Balanced at bt
  have one : t 0 = 1 ∨ t 1 = 1 ∨ t 2 = 1 := by omega
  have neg : t 0 = -1 ∨ t 1 = -1 ∨ t 2 = -1 := by omega
  have pos : ∃ i, t i = 1 := by
    rcases one with e | e | e
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  have neg' : ∃ j, t j = -1 := by
    rcases neg with e | e | e
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  obtain ⟨i, hi⟩ := pos
  obtain ⟨j, hj⟩ := neg'
  exact ⟨i, j, by rintro rfl; omega, hi, hj⟩

private theorem pair_bounds {t : Transfer} (bt : Balanced t) (ht : Tiny t)
    {i j : Fin 3} (ne : i ≠ j) : -1 ≤ t i + t j ∧ t i + t j ≤ 1 := by
  unfold Balanced at bt
  have h0 := abs_le.mp (ht 0)
  have h1 := abs_le.mp (ht 1)
  have h2 := abs_le.mp (ht 2)
  fin_cases i <;> fin_cases j <;> simp at ne ⊢ <;> omega

private theorem agree {s t : Transfer} (bs : Balanced s) (bt : Balanced t)
    {i j : Fin 3} (ne : i ≠ j) (hi : s i = t i) (hj : s j = t j) : s = t := by
  unfold Balanced at bs bt
  funext l
  fin_cases i <;> fin_cases j <;> simp at ne hi hj <;> fin_cases l <;> simp <;> omega

/-- Coordinate signs suffice, even when some allowed roots are reversible. -/
theorem allow_of_signs (d : Display a) (h : D.Valid d K P) (i : I)
    {t : Transfer} (bt : Balanced t) (ht : Tiny t)
    (pos : ∀ j, 0 < t j → ∃ s, D.allow i s ∧ Tiny s ∧ 0 < s j)
    (neg : ∀ j, t j < 0 → ∃ s, D.allow i s ∧ Tiny s ∧ s j < 0) :
    D.allow i t := by
  by_cases zero : t = 0
  · exact zero ▸ h.zero i
  obtain ⟨j, l, ne, hj, hl⟩ := indices bt ht zero
  obtain ⟨s, hs, ts, sj⟩ := pos j (by omega)
  obtain ⟨u, hu, tu, ul⟩ := neg l (by omega)
  have balanced (x) (hx : D.allow i x) : Balanced x := by
    obtain ⟨w, rfl⟩ := h.realizes i x hx
    exact balanced_read D w i
  have bs := balanced s hs
  have bu := balanced u hu
  have s1 := abs_le.mp (ts j)
  have u1 := abs_le.mp (tu l)
  by_cases sl : s l = t l
  · exact agree bs bt ne (by omega) sl ▸ hs
  by_cases uj : u j = t j
  · exact agree bu bt ne uj (by omega) ▸ hu
  have sum : Balanced (s + u) := by
    simp only [Balanced, Pi.add_apply] at bs bu ⊢
    omega
  have sp := pair_bounds bs ts ne
  have up := pair_bounds bu tu ne
  have s2 := abs_le.mp (ts l)
  have u2 := abs_le.mp (tu j)
  have eq := agree sum bt ne (by rw [Pi.add_apply]; omega) (by rw [Pi.add_apply]; omega)
  exact eq ▸ h.add i s u hs hu

end GroupOptimization.GeneralDeltaIP.Packing.OrderPort
