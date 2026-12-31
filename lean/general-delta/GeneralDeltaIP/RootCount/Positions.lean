import GeneralDeltaChallenges.RootCount

/-! # Testing a trace at two positions

One entry of a root is positive and one is zero. If a balanced trace
has the opposite values there, balance forces the third entry as well.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

theorem Root.positions {t : Transfer} (h : Root t) :
    ∃ p r, t p = 1 ∧ t r = 0 := by
  have a := abs_le.mp (h.1 0)
  have b := abs_le.mp (h.1 1)
  have c := abs_le.mp (h.1 2)
  have bal := h.2.1
  have nz : t 0 ≠ 0 ∨ t 1 ≠ 0 ∨ t 2 ≠ 0 := by
    by_contra! eq
    exact h.2.2 (by funext j; fin_cases j <;> simp [eq.1, eq.2.1, eq.2.2])
  have one : ∃ p, t p = 1 := by
    by_contra! no
    have := no 0
    have := no 1
    have := no 2
    omega
  have zero : ∃ r, t r = 0 := by
    by_contra! no
    have := no 0
    have := no 1
    have := no 2
    omega
  obtain ⟨p, hp⟩ := one
  obtain ⟨r, hr⟩ := zero
  exact ⟨p, r, hp, hr⟩

theorem Root.opposite_of_entries {t v : Transfer} (h : Root t)
    {p r : Fin 3} (hp : t p = 1) (hr : t r = 0)
    (bal : v 0 + v 1 + v 2 = 0) (neg : v p = -1) (zero : v r = 0) : v = -t := by
  have sum := h.2.1
  have all : v 0 = -t 0 ∧ v 1 = -t 1 ∧ v 2 = -t 2 := by
    fin_cases p <;> fin_cases r <;> simp at hp hr neg zero <;> omega
  funext j
  fin_cases j <;> simp [all.1, all.2.1, all.2.2]

end GroupOptimization.GeneralDeltaIP.Packing
