import GeneralDeltaChallenges.MidpointBox
import GeneralDeltaIP.SortedScore.Results

/-! # Combining midpoint inequalities for local scores -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset

variable {V W J : Type} {D : (V → ℤ) → Prop} {F : (V → ℤ) → ℤ}

theorem Site.valid_midpoint {n k : ℕ} {A : Site n k} (ok : A.Valid) :
    Midpoint A.doubled A.doubleScore :=
  fun _ _ hx hy ↦ A.midpoint ok hx hy

theorem Midpoint.pullback (h : Midpoint D F) (p : (W → ℤ) → V → ℤ)
    (even : ∀ x y, p (evenMid x y) = evenMid (p x) (p y))
    (odd : ∀ x y, p (oddMid x y) = oddMid (p x) (p y)) :
    Midpoint (fun x ↦ D (p x)) (fun x ↦ F (p x)) := by
  intro x y hx hy
  simpa only [even,odd] using h hx hy

/-- The ground and either sign of a single height commute with both midpoints. -/
theorem Midpoint.signed (h : Midpoint D F) (p : (W → ℤ) → V → ℤ)
    (coord : ∀ i, (∀ x, p x i = 0) ∨ ∃ j, (∀ x, p x i = x j) ∨ (∀ x, p x i = -x j)) :
    Midpoint (fun x ↦ D (p x)) (fun x ↦ F (p x)) := by
  apply h.pullback p
  · intro x y
    funext i
    rcases coord i with e | ⟨j,e|e⟩ <;> simp only [evenMid,e]
    · decide
    · rw [← neg_add,evenHalf_neg]
  intro x y
  funext i
  rcases coord i with e | ⟨j,e|e⟩ <;> simp only [oddMid,e]
  · decide
  · rw [← neg_add,oddHalf_neg]

theorem Midpoint.sum [Fintype J] {E : J → (V → ℤ) → Prop} {f : J → (V → ℤ) → ℤ}
    (h : ∀ j, Midpoint (E j) (f j)) :
    Midpoint (fun x ↦ ∀ j, E j x) (fun x ↦ ∑ j, f j x) := by
  intro x y hx hy
  have part (j) := h j (hx j) (hy j)
  refine ⟨fun j ↦ (part j).1,fun j ↦ (part j).2.1,?_⟩
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun j _ ↦ (part j).2.2

theorem Midpoint.restrict (h : Midpoint D F) {P : (V → ℤ) → Prop}
    (closed : ∀ ⦃x y⦄, P x → P y → P (evenMid x y) ∧ P (oddMid x y)) :
    Midpoint (fun x ↦ D x ∧ P x) F := by
  intro x y hx hy
  obtain ⟨e,o,sum⟩ := h hx.1 hy.1
  obtain ⟨a,b⟩ := closed hx.2 hy.2
  exact ⟨⟨e,a⟩,⟨o,b⟩,sum⟩

theorem Midpoint.box (h : Midpoint D F) (l u : V → ℤ) :
    Midpoint (fun x ↦ D x ∧ ∀ i, l i ≤ x i ∧ x i ≤ u i) F := by
  apply h.restrict
  intro x y hx hy
  constructor <;> intro i <;> have a := hx i <;> have b := hy i <;>
    simp only [evenMid,oddMid,evenHalf,oddHalf] <;> omega

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
