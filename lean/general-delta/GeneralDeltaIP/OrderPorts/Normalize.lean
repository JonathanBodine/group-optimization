import GeneralDeltaIP.OrderPorts.Corners

/-!
# Tying the center of an inward star to its first neighbor

No tail is a star center. Each center occurs in a unique slot, so we
can reset all center potentials at once without changing any reading.
For tied potentials the readings determine all edge differences.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}


def Tied (D : Ports I a n) (G : Graph v a) (p : Fin v → ℤ) : Prop :=
  ∀ i f, D.slot i = .triple f → p (G.head (f 0)) = p (G.tail (f 0))

private def Move (D : Ports I a n) (G : Graph v a) (x y : Fin v) : Prop :=
  ∃ i f, D.slot i = .triple f ∧ G.head (f 0) = x ∧ G.tail (f 0) = y

variable (h : D.Valid (.cographic v G) K P)
include h

private theorem unique_slot {i j : I} {e : Fin a}
    (hi : e ∈ (D.slot i).uses) (hj : e ∈ (D.slot j).uses) : i = j :=
  by_contra fun ne ↦ Set.disjoint_left.mp (h.apart i j ne) hi hj

private theorem unique_move {x y z : Fin v} (f : Move D G x y) (g : Move D G x z) :
    y = z := by
  obtain ⟨i, u, ei, rfl, rfl⟩ := f
  obtain ⟨j, w, ej, eq, rfl⟩ := g
  have same := unique_slot h ((star h i ei).2.1 _ eq) (show w 0 ∈ (D.slot j).uses by
    rw [ej]; exact ⟨0, rfl⟩)
  subst j
  rw [Slot.triple.inj (ei.symm.trans ej)]

private theorem no_move (base : Fin v) (i : I) (j : Fin 3) (s : D.slot i ≠ .empty) :
    ¬ ∃ y, Move D G (corners G base (D.slot i) j) y := by
  rintro ⟨_, l, f, el, eq, rfl⟩
  have tail := (star h l el).2.2
  cases e : D.slot i with
  | empty => exact s e
  | triple u => rw [e] at eq; exact tail _ eq.symm
  | single a =>
    have head : G.head a ≠ G.head (f 0) := by
      intro same
      have il := unique_slot h (show a ∈ (D.slot i).uses by rw [e]; exact rfl)
        ((star h l el).2.1 _ same)
      subst l
      cases e.symm.trans el
    rw [e] at eq
    fin_cases j
    · exact tail a eq.symm
    · exact head eq.symm
    · exact head eq.symm

theorem normalize (base : Fin v) (p : Fin v → ℤ) :
    ∃ q, Tied D G q ∧ ∀ i, D.read (tension G q) i = D.read (tension G p) i := by
  classical
  let q (x : Fin v) := if u : ∃ y, Move D G x y then p u.choose else p x
  refine ⟨q, ?_, ?_⟩
  · intro i f eq
    have m : Move D G (G.head (f 0)) (G.tail (f 0)) := ⟨i, f, eq, rfl, rfl⟩
    have none : ¬ ∃ y, Move D G (G.tail (f 0)) y := by
      rintro ⟨_, l, g, el, same, _⟩
      exact (star h l el).2.2 _ same.symm
    dsimp only [q]
    rw [dite_eq_left (show ∃ y, Move D G (G.head (f 0)) y from ⟨_, m⟩), dite_eq_right none]
    exact congrArg p (unique_move h (Exists.choose_spec _) m)
  · intro i
    by_cases e : D.slot i = .empty
    · simp [Ports.read, e, Slot.trace]
    funext j
    rw [read_tension h base, read_tension h base]
    simp [q, no_move h base i _ e]

theorem constant_of_zero {p : Fin v → ℤ} (tie : Tied D G p)
    (zero : ∀ i, D.read (tension G p) i = 0) (x y : Fin v) : p x = p y := by
  have edge (l : Fin a) : p (G.head l) = p (G.tail l) := by
    obtain ⟨i, hl⟩ := h.cover l
    have read := zero i
    unfold Ports.read at read
    cases e : D.slot i with
    | empty => rw [e] at hl; exact False.elim hl
    | single u =>
      rw [e] at hl read
      obtain rfl : l = u := hl
      exact sub_eq_zero.mp (congrFun read 0)
    | triple f =>
      rw [e] at hl read
      obtain ⟨j, rfl⟩ := hl
      have z : tension G p (f 0) = 0 := sub_eq_zero.mpr (tie i f e)
      have one : tension G p (f 1) = tension G p (f 0) := sub_eq_zero.mp (congrFun read 1)
      have two : tension G p (f 2) = tension G p (f 1) := sub_eq_zero.mp (congrFun read 2)
      apply sub_eq_zero.mp
      change tension G p (f j) = 0
      fin_cases j
      · exact z
      · exact one.trans z
      · exact two.trans (one.trans z)
  have path := connected h x y
  induction path with
  | rel x y adj =>
    obtain ⟨l, _, rfl, rfl⟩ := adj
    exact (edge l).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

end GroupOptimization.GeneralDeltaIP.Packing.OrderPort
