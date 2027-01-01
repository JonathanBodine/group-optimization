import GeneralDeltaChallenges.Paper3Cells
import GeneralDeltaIP.Paper3.LinearDistance
import GeneralDeltaIP.CellOrder.Cut
import GeneralDeltaIP.DeviceCell.Results
import GeneralDeltaIP.DeviceRestore.Results
import GeneralDeltaIP.FlagDual.Results

/-!
# Internally four-connected and triangle-display bounds (Proposition 3.7(2))

Work on the dual of the display. Its cells have order at most two.
The existing thin-cell test treats internal minors with at most three
surviving labels per cell. The other minors reduce to a single cell.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

variable {E C : Type} [Fintype E] [Fintype C] {R : Space E} {t : E → C}

omit [Fintype C] in
theorem TriangleDisplay.order (hr : TriangleDisplay R t) (c : C) :
    cutOrder (dual R) (t ⁻¹' {c}) ≤ 2 := by
  obtain ⟨_, _, _, _, cells, eq⟩ := hr
  rw [eq]
  exact cells.cutOrder_le c

theorem TriangleDisplay.test (hr : TriangleDisplay R t) (d : ℕ)
    (h : ∀ c, regularDistance (project R (t ⁻¹' {c})) ≤ d) :
    InternalTest (dual R) (max (d+2+5) 6) := by
  apply Device.internal (dual R) t (d+2) 6 hr.order
  · intro c
    let S := t ⁻¹' {c}
    have hs : regularDistance (sectionSpace (dual R) S) ≤ d := by
      rw [← dual_project, regularDistance_dual]
      exact h c
    apply (regularDistance_triangle _ (sectionSpace (dual R) S)).trans
    rw [distance_comm, ← cutOrder_eq_distance]
    exact (Nat.add_le_add (hr.order c) hs).trans_eq (Nat.add_comm _ _)
  obtain ⟨M, _, Y, f, cells, eq⟩ := hr
  rw [eq]
  exact Device.cellTest t Y f cells

theorem internalCells : InternalCells := by
  intro k a
  let k' := k + 2*a
  let d := max a (2 * k' * a)
  obtain ⟨b₁, first⟩ := internalBound k a
  obtain ⟨b₂, second⟩ := internalBound k' (max (d+2+5) 6)
  refine ⟨max b₁ (a+b₂), ?_⟩
  intro E _ U h alt
  rcases alt with ht | ⟨C, _, t, R, display, near, cells⟩
  · exact (first U h ht).trans (le_max_left _ _)
  have count : nonregularity R ≤ k' := by
    have hc := lipschitz R U
    rw [codimSum_comm] at hc
    exact hc.trans (Nat.add_le_add h
      ((codimSum_le_twice_distance _ _).trans (Nat.mul_le_mul_left _ near)))
  have each (c : C) : regularDistance (project R (t ⁻¹' {c})) ≤ d := by
    rcases cells c with hc | hc
    · exact hc.trans (le_max_left _ _)
    have hm : nonregularity (project R (t ⁻¹' {c})) ≤ k' :=
      (Nat.le_add_right _ _).trans ((concat R _).trans count)
    exact (linearDistance _).1.trans ((Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 hm) hc).trans (le_max_right _ _))
  have dualcount := (dual_eq R).trans_le count
  have cost := second (dual R) dualcount (display.test d each)
  rw [regularDistance_dual] at cost
  exact (regularDistance_triangle U R).trans
    ((Nat.add_le_add near cost).trans (le_max_right _ _))

end GroupOptimization.GeneralDeltaIP.Paper.S3
