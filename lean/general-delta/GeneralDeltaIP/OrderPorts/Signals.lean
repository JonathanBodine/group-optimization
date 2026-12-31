import GeneralDeltaIP.OrderPorts.Compare

/-!
# Reading every pair of an occurrence

For three cyclic positions, every distinct pair is consecutive in one
of the two directions. Choose the trace index once for that pair. The
same index then bounds the difference for every displayed signal.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}


variable (h : D.Valid (.cographic v G) K P) (base : Fin v)
include h base

private theorem pair_index (i : I) (x y : Fin v) :
    ∃ j : Fin 3, x ∈ occ D G base i → y ∈ occ D G base i →
      ∀ p : Fin v → ℤ, |p y - p x| ≤ |D.read (tension G p) i j| := by
  by_cases hx : x ∈ occ D G base i
  case neg => exact ⟨0, fun h ↦ (hx h).elim⟩
  by_cases hy : y ∈ occ D G base i
  case neg => exact ⟨0, fun _ h ↦ (hy h).elim⟩
  obtain ⟨s, _, rfl⟩ := mem_image.mp hx
  obtain ⟨t, _, rfl⟩ := mem_image.mp hy
  have cycle : ∀ j l : Fin 3, j = l ∨ j = l - 1 ∨ l = j - 1 := by decide
  rcases cycle s t with eq | eq | eq
  · subst s
    exact ⟨0, fun _ _ p ↦ by rw [sub_self, abs_zero]; exact abs_nonneg _⟩
  · refine ⟨t, fun _ _ p ↦ ?_⟩
    rw [read_tension h base, eq, abs_sub_comm]
  · refine ⟨s, fun _ _ p ↦ ?_⟩
    rw [read_tension h base, eq]

private theorem charge {y : Fin n → ℝ} {z : Fin a → ℤ}
    (tiny : ∀ i, Tiny (D.read z i)) (paid : ∀ i j, D.read z i j ≠ 0 → |y (D.tag i j)| = 1)
    {p : Fin v → ℤ} (eq : ∀ i, D.read (tension G p) i = D.read z i)
    (i : I) (x w : Fin v) (hx : x ∈ occ D G base i) (hw : w ∈ occ D G base i) :
    (p w : ℝ) - p x ≤ |y (D.tag i (pair_index h base i x w).choose)| := by
  let j := (pair_index h base i x w).choose
  have b : |p w - p x| ≤ |D.read (tension G p) i j| :=
    (pair_index h base i x w).choose_spec hx hw p
  rw [eq] at b
  have le : (p w : ℝ) - p x ≤ ((|D.read z i j| : ℤ) : ℝ) := by
    exact_mod_cast (le_abs_self _).trans b
  apply le.trans
  by_cases hz : D.read z i j = 0
  · rw [hz, abs_zero, Int.cast_zero]
    exact abs_nonneg _
  · rw [paid i j hz]
    exact_mod_cast tiny i j

theorem signals :
    ∃ tag : I → Fin v → Fin v → Fin n,
      ∀ y, P y → ∃ p : Fin v → ℤ, @Increases _ (order D G) p ∧
        ∀ i, ∀ x ∈ occ D G base i, ∀ w ∈ occ D G base i, (p w : ℝ) - p x ≤ |y (tag i x w)| := by
  refine ⟨fun i x w ↦ D.tag i (pair_index h base i x w).choose, ?_⟩
  intro y hy
  obtain ⟨z, feasible, tiny, paid⟩ := h.visible y hy
  obtain ⟨i, cost⟩ := h.nontrivial z feasible
  obtain ⟨q, hq⟩ := feasible.1
  have hz : z = tension G q := funext hq
  obtain ⟨p, tie, same⟩ := normalize h base q
  rw [← hz] at same
  have fit : Fits D G p := by
    refine ⟨tie, fun l ↦ ?_⟩
    rw [same]
    exact ⟨feasible.2.1 l, tiny l⟩
  rw [← same] at cost
  refine ⟨p, ⟨fun _ _ le ↦ le p fit, paid_increase h base fit cost⟩, ?_⟩
  exact fun l x hx w hw ↦ charge h base tiny paid same l x w hx hw

end GroupOptimization.GeneralDeltaIP.Packing.OrderPort
