import GeneralDeltaChallenges.PerimeterSchedule

/-! # Length and separation of the scheduled strips -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Switch

variable {J : Type} {N t : ℕ} {u : PairIndex J → ℕ}

/-- Both extents of a pair together occupy exactly the interval between its marks. -/
private theorem range_iff (sch : Schedule N u) (i : J) (t : ℕ) :
    u (i,false) ≤ t ∧ t ≤ u (i,true) ↔
      extent u (i,false) t ∨ extent u (i,true) t := by
  have := sch.1 i
  simp only [extent,body,start,stop,Bool.false_eq_true,↓reduceIte]
  omega

private theorem inside (sch : Schedule N u) {i : PairIndex J} (h : extent u i t) :
    u (i.1,false) ≤ t ∧ t ≤ u (i.1,true) := by
  rcases i with ⟨i,_|_⟩
  · exact (range_iff sch i t).mpr (.inl h)
  exact (range_iff sch i t).mpr (.inr h)

theorem unique : Unique := by
  intro J N u sch i j t hi hj
  have same : i.1 = j.1 := by
    by_contra ne
    have := sch.2 _ _ ne
    have := inside sch hi
    have := inside sch hj
    omega
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  change i = j at same
  subst j
  have := sch.1 i
  cases b <;> cases c <;> simp only [extent,body,start,stop,Bool.false_eq_true,↓reduceIte] at hi hj
  all_goals first | rfl | omega

theorem lengths : Lengths := by
  rintro J N u sch ⟨i,b⟩
  have len := sch.1 i
  have free : openRow u (nextRow (u (i,b)) b) := by
    intro j occ
    have here := inside sch occ
    by_cases eq : i = j.1
    · rw [← eq] at here
      cases b <;> simp [nextRow] at here
      omega
    have sep := sch.2 _ _ eq
    cases b <;> simp [nextRow] at here <;> omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,free⟩ <;>
    cases b <;> simp [body,start,stop,nextRow] at * <;> omega

/-- Start with a four-row interval ending at the requested row, clamped at
the lower boundary. If a pair obstructs it, the gap after that pair suffices. -/
theorem openInterval : OpenInterval := by
  intro J N u sch size t lo hi free
  let l := max 1 (t-3)
  by_cases ok : ∀ y, l ≤ y → y ≤ l+3 → openRow u y
  · refine ⟨l,?_,?_,?_,?_,ok⟩ <;> unfold l <;> omega
  push Not at ok
  obtain ⟨y,hy,hy',bad⟩ := ok
  unfold openRow at bad
  push Not at bad
  obtain ⟨i,occ⟩ := bad
  have here := inside sch occ
  have bounds := sch.1 i.1
  have after : u (i.1,true) < t := by
    by_contra! ge
    have mem : u (i.1,false) ≤ t ∧ t ≤ u (i.1,true) := by unfold l at *; omega
    exact ((range_iff sch i.1 t).mp mem).elim (free _) (free _)
  refine ⟨t,lo,le_rfl,Nat.le_add_right _ _,?_,?_⟩
  · unfold l at *
    omega
  intro z hz hz' j hit
  have there := inside sch hit
  by_cases eq : i.1 = j.1
  · rw [← eq] at there
    omega
  have sep := sch.2 _ _ eq
  unfold l at *
  omega

end GroupOptimization.GeneralDeltaIP.Perimeter
