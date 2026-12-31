import GeneralDeltaChallenges.BoxStep

/-! # Backward closed sets give inward tangent directions -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Clause (Literal)
open scoped Classical

variable {V : Type} {C : System V} {s : Step V} {x t : V → ℤ} {N : Finset V}

private noncomputable def inward (s : Step V) (N : Finset V) (i : V) := -(s.offset N i : ℚ)

/-- Positive inward motion requires a negative literal. -/
private theorem rises (close : s.close x t) (sub : N ⊆ s.D) (i : Literal V)
    (pos : 0 < atLit (inward s N) i) :
    i = s.neg i.1 ∧ i.1 ∈ N ∧ atLit (inward s N) i = 1 ∧
    atLit (grid t) i = ((atLit x i : ℤ) : ℚ) - 1 / 2 := by
  rcases i with ⟨i,b⟩
  by_cases h : i ∈ N
  · have e := close i
    simp only [sub h, ↓reduceIte] at e
    cases b <;> cases hs : s.dir i <;>
      norm_num [atLit, act, inward, Step.offset, h, hs] at pos <;>
      simp [atLit, act, Step.neg, inward, Step.offset, grid, e, h, hs] <;> ring
  simp [atLit, act, inward, Step.offset, h] at pos

/-- A literal displaced above its original value is outward. -/
private theorem outward (close : s.close x t) (N : Finset V) (i : Literal V)
    (pos : ((atLit x i : ℤ) : ℚ) < atLit (grid t) i) :
    i = s.pos i.1 ∧ i.1 ∈ s.D ∧ (i.1 ∈ N → atLit (inward s N) i = -1) := by
  rcases i with ⟨i,b⟩
  by_cases h : i ∈ s.D
  · have e := close i
    simp only [h, ↓reduceIte] at e
    cases b <;> cases hs : s.dir i <;>
      simp [atLit, act, grid, e, hs] at pos <;>
      first | linarith | simp [atLit, act, Step.pos, inward, Step.offset, h, hs]
  cases b <;> simp [atLit, act, grid, close i, h] at pos

private theorem balance (hx : holds C x) (close : s.close x t)
    (back : Motion.backward (s.rules C (grid t)) N) {i j : Literal V}
    (tightij : tight C (grid t) i j) (pos : 0 < atLit (inward s N) i) :
    atLit (inward s N) i + atLit (inward s N) j ≤ 0 := by
  obtain ⟨ineg, hi, one, lower⟩ := rises close back.1 i pos
  have orig : ((atLit x i : ℤ) : ℚ) + (atLit x j : ℤ) ≤ C.bound i j := by
    exact_mod_cast hx.2 i j tightij.1
  obtain ⟨jpos, hj, move⟩ := outward close N j (by linarith [tightij.2])
  have arrow : (s.rules C (grid t)).arrow j.1 i.1 := by
    refine ⟨hj, back.1 hi, ?_⟩
    rw [← jpos, ← ineg]
    exact ⟨(signs C).symm tightij.1, by rw [add_comm, C.symm]; exact tightij.2⟩
  rw [one, move (back.2 _ _ arrow hi)]
  norm_num

theorem backStep : BackStep := by
  intro V C s x t hx close _ N back
  change tangent C (allLimits x) (grid t) (inward s N)
  refine ⟨?_, ?_, ?_⟩
  · intro i eq
    by_contra! pos
    have orig : ((atLit x i : ℤ) : ℚ) ≤ C.upper i := by exact_mod_cast hx.1 i
    linarith [(rises close back.1 i pos).2.2.2]
  · intro i j edge eq
    by_cases hi : 0 < atLit (inward s N) i
    · exact balance hx close back ⟨edge, eq⟩ hi
    by_cases hj : 0 < atLit (inward s N) j
    · rw [add_comm]
      exact balance hx close back
        ⟨(signs C).symm edge, by rw [add_comm, C.symm]; exact eq⟩ hj
    exact add_nonpos (le_of_not_gt hi) (le_of_not_gt hj)
  · intro i eq
    by_contra! pos
    unfold allLimits at eq
    push_cast at eq
    linarith [(rises close back.1 i pos).2.2.2]

end GroupOptimization.GeneralDeltaIP.Stable.Box
