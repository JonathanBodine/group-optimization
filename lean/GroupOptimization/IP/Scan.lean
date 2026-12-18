import GroupOptimization.IP.Tableau

/-!
# Computing an integral projection on a TU kernel

Scan each row in order and take its first available pivot. A zero row is
left untouched and subsequently stays zero. The entire augmented matrix
remains TU throughout, independently of rank and rectangularity.
-/

namespace GroupOptimization.IP.Elimination

open Polyhedra Matrix

variable {p n : ℕ} {T : Mat ℤ p n} {M : Tableau p n}

/-- Process one original row, searching only the original columns. -/
def advance (M : Tableau p n) (r : Fin p) : Tableau p n :=
  match (List.finRange n).find? (fun j ↦ decide (M (.inl r) (.inl j) ≠ 0)) with
  | none => M
  | some c => reduce M r c

theorem Good.advance (h : Good T M) (r : Fin p) : Good T (advance M r) := by
  unfold Elimination.advance
  split
  · exact h
  next c hc =>
    have he := List.find?_some hc
    exact h.reduce (of_decide_eq_true he)

theorem advance_clears (h : Good T M) (r : Fin p) (j : Fin n) :
    advance M r (.inl r) (.inl j) = 0 := by
  unfold advance
  cases hc : (List.finRange n).find? (fun u ↦ decide (M (.inl r) (.inl u) ≠ 0)) with
  | none =>
    simpa using List.find?_eq_none.mp hc j (List.mem_finRange j)
  | some c =>
    have he := List.find?_some hc
    exact erase_row h.tu (of_decide_eq_true he) _

theorem advance_keeps {i : Fin p} (hz : ∀ j, M (.inl i) (.inl j) = 0)
    (r : Fin p) (j : Fin n) : advance M r (.inl i) (.inl j) = 0 := by
  unfold advance
  cases (List.finRange n).find? (fun u ↦ decide (M (.inl r) (.inl u) ≠ 0))
  · exact hz _
  simp [reduce, erase, hz]

theorem Good.scan (h : Good T M) (rs : List (Fin p)) : Good T (rs.foldl Elimination.advance M) := by
  induction rs generalizing M with
  | nil => exact h
  | cons r rs ih => exact ih (h.advance r)

theorem scan_clears (h : Good T M) (rs : List (Fin p)) (i : Fin p)
    (hi : i ∈ rs ∨ ∀ j, M (.inl i) (.inl j) = 0) (j : Fin n) :
    rs.foldl advance M (.inl i) (.inl j) = 0 := by
  induction rs generalizing M with
  | nil => exact (hi.resolve_left List.not_mem_nil) j
  | cons r rs ih =>
    apply ih (h.advance r)
    rw [List.mem_cons] at hi
    rcases hi with (rfl | hi) | hz
    · exact Or.inr (advance_clears h _)
    · exact Or.inl hi
    exact Or.inr (advance_keeps hz r)

/-- The terminal tableau. -/
def finish (T : Mat ℤ p n) : Tableau p n :=
  (List.finRange p).foldl advance (start T)

theorem good_finish (h : TotallyUnimodular T) : Good T (finish T) :=
  (good_start h).scan _

/-- Integer kernel projection. -/
def proj (T : Mat ℤ p n) : Mat ℤ n n := left (finish T)

/-- Additive correction to the identity, in coordinates of the old rows. -/
def shift (T : Mat ℤ p n) : Mat ℤ n p := right (finish T)

theorem proj_eq (h : TotallyUnimodular T) : proj T = 1 + shift T * T :=
  (good_finish h).left_eq

theorem mul_proj (h : TotallyUnimodular T) : T * proj T = 0 := by
  ext i j
  exact ((good_finish h).prod i j).trans
    (scan_clears (good_start h) _ i (Or.inl (List.mem_finRange i)) j)

end GroupOptimization.IP.Elimination
