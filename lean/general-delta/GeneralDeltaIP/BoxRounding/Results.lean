import GeneralDeltaChallenges.BoxRounding

/-! # Rounding arbitrary doubled coordinates

For a given signed endpoint the selected bit realizes either the high
or the low contribution. A low contribution is handled by the partner's
unary test. Only two high contributions require the binary prohibition.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Clause (Literal)

variable {V : Type}

private theorem at_low (t : V → ℤ) (b : V → Bool) (i : Literal V)
    (h : b i.1 ≠ i.2) : atLit (choose t b) i = low t i := by
  have eq : b i.1 = !i.2 := by
    cases a : b i.1 <;> cases c : i.2 <;> simp_all
  simp only [atLit, choose, low, eq]

private theorem low_le (t : V → ℤ) (b : V → Bool) (i : Literal V) :
    low t i ≤ atLit (choose t b) i := by
  rcases i with ⟨v,s⟩
  cases s <;> cases h : b v <;> simp [low, atLit, choose, option, act, h]

private theorem pair_bound {C : System V} {t : V → ℤ} {b : V → Bool}
    (fits : Clause.Fits (rounding C t) b) (i j : Literal V) (e : edge C i j) :
    atLit (choose t b) i + atLit (choose t b) j ≤ C.bound i j := by
  by_cases hj : b j.1 = j.2
  · by_cases hi : b i.1 = i.2
    · have ok : ¬ bad C t i j := by
        simpa only [hi, hj, Prod.mk.eta] using
          (show ¬ bad C t (i.1,b i.1) (j.1,b j.1) from fits.2 i.1 j.1)
      have bound : high t i + high t j ≤ C.bound i j :=
        le_of_not_gt fun lt ↦ ok ⟨e,lt⟩
      simpa only [atLit, choose, hi, hj, Prod.mk.eta, high] using bound
    rw [at_low t b i hi, add_comm, C.symm i j]
    exact (fits.1 j.1).2.2 j.2 i ((signs C).symm e)
  rw [at_low t b j hj]
  exact (fits.1 i.1).2.2 i.2 j e

theorem roundingExact : Rounding := by
  intro V C t b
  constructor
  · intro fits
    exact ⟨⟨fun i ↦ (fits.1 i.1).2.1 i.2, pair_bound fits⟩,fun i ↦ (fits.1 i).1⟩
  rintro ⟨⟨unary,pair⟩,parity⟩
  constructor
  · intro i
    refine ⟨parity i,fun s ↦ unary (i,s),?_⟩
    intro s j e
    exact le_trans (add_le_add_right (low_le t b j) _) (pair (i,s) j e)
  intro i j badPair
  exact (not_lt_of_ge (pair (i,b i) (j,b j) badPair.1)) badPair.2

theorem retainPacking : RetainPacking := by
  intro V C t r pack m B dis fails
  apply pack B dis
  rintro i ⟨color,ok⟩
  exact fails i ⟨color,fun x y hx hy ban ↦ ok x y hx hy ban.1⟩

theorem near : Near := by
  intro V x t h
  refine ⟨fun i ↦ if floor t i < x i then true else false,?_,?_⟩
  · funext i
    have a := abs_le.mp (h i)
    by_cases hl : floor t i < x i
    · simp [choose, option, hl]
      unfold floor at *
      omega
    simp [choose, option, hl]
    unfold floor at *
    omega
  intro i hi
  have a := abs_le.mp (h i)
  by_cases hl : floor t i < x i
  · unfold floor at hl
    omega
  simp [hl] at hi

end GroupOptimization.GeneralDeltaIP.Stable.Box
