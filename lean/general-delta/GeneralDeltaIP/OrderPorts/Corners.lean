import GeneralDeltaChallenges.Ports

/-!
# Potential differences on cographic slots

Repeat the head of a singleton to obtain a cyclic three-position list.
For an inward star, all heads coincide and cancel. An empty slot uses
only a fixed base vertex, so none of its differences contributes.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}


def tension (G : Graph v a) (p : Fin v → ℤ) (l : Fin a) : ℤ :=
  p (G.head l) - p (G.tail l)

def corners (G : Graph v a) (base : Fin v) : Slot a → Fin 3 → Fin v
  | .empty => fun _ ↦ base
  | .single e => ![G.tail e, G.head e, G.head e]
  | .triple f => fun j ↦ G.tail (f j)

def occ (D : Ports I a n) (G : Graph v a) (base : Fin v) (i : I) : Finset (Fin v) :=
  univ.image (corners G base (D.slot i))

theorem mem_occ (D : Ports I a n) (G : Graph v a) (base : Fin v) (i : I) (j : Fin 3) :
    corners G base (D.slot i) j ∈ occ D G base i := mem_image_of_mem _ (mem_univ _)

variable (h : D.Valid (.cographic v G) K P)
include h

theorem connected : G.Connected := h.shape.1

theorem star (i : I) {f} (eq : D.slot i = .triple f) :
    (∀ j, G.head (f j) = G.head (f 0)) ∧
    (∀ e, G.head e = G.head (f 0) → e ∈ (D.slot i).uses) ∧
    (∀ e, G.tail e ≠ G.head (f 0)) := by
  obtain ⟨_, c, all, inward, _⟩ := h.shape.2.2 i f eq
  have hc := (inward (f 0) ⟨0, rfl⟩).1
  rw [hc]
  refine ⟨fun j ↦ (inward (f j) ⟨j, rfl⟩).1, ?_, ?_⟩
  · intro e he
    rw [eq, Slot.uses, all]
    exact Or.inr he
  · intro e he
    exact (inward e (by rw [all]; exact Or.inl he)).2 he

theorem read_tension (base : Fin v) (p : Fin v → ℤ) (i : I) (j : Fin 3) :
    D.read (tension G p) i j =
      p (corners G base (D.slot i) (j - 1)) - p (corners G base (D.slot i) j) := by
  unfold Ports.read
  cases eq : D.slot i with
  | empty => simp [Slot.trace, corners]
  | single e =>
    fin_cases j
    · rfl
    · change -(p (G.head e) - p (G.tail e)) = p (G.tail e) - p (G.head e)
      omega
    · change 0 = p (G.head e) - p (G.head e)
      omega
  | triple f =>
    simp only [Slot.trace, tension, corners, (star h i eq).1]
    omega

end GroupOptimization.GeneralDeltaIP.Packing.OrderPort
