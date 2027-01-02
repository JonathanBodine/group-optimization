import TrimodularChallenges.Chart
import TrimodularIP.Algorithm.Label

/-!
# Two qualifications to the external subroutines in §2.1

The LP in item 1 may contain a line even when the optimal value is
finite. In item 3 the bounds on Dy allow an unbounded objective on y.
These examples concern the general wording of the subroutines. They
do not satisfy the stronger rank hypotheses used in the applications.
-/

namespace GroupOptimization.TrimodularIP.Issues

open Matrix

/-- The rational constraints 0 ≤ 0x ≤ 1 on a single real variable. -/
def line : UnitBox (Fin 1) 1 := ⟨0, 0, ∅⟩

theorem line_feasible (x : Fin 1 → ℝ) : line.Feasible x := by
  simp [UnitBox.Feasible, UnitBox.slack, line, Circuits.realMat]

/-- Item 1. Even the rational origin attains the maximum zero, but
every point lies in the interior of a nondegenerate segment in the LP. -/
theorem finite_optimum_without_vertex :
    line.Feasible 0 ∧
    IsGreatest {v : ℝ | ∃ x, line.Feasible x ∧ (0 : Fin 1 → ℝ) ⬝ᵥ x = v} 0 ∧
    ¬ ∃ x, line.Vertex x := by
  refine ⟨line_feasible _, ⟨⟨0, line_feasible _, by simp⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    simp
  rintro ⟨x, hx⟩
  exact one_ne_zero (hx.2 1 (line_feasible _) (line_feasible _))

/-- Equation (tu-label) with one zero row, no fixed rows, zero labels
and target zero. The congruence is expressed using integer representatives. -/
def zeroLabel (p : ℤ) : Label (Fin 1) 1 := ⟨0, ∅, 0, p, 0⟩

theorem zeroLabel_feasible (p : ℤ) (y : Fin 1 → ℤ) : (zeroLabel p).Feasible y := by
  constructor <;> simp [zeroLabel]

/-- The arbitrary rational cost row w = (-1) from item 3 acts directly
on y. The more restrictive Label.Answer evaluates a cost on Dy. -/
def cost (y : Fin 1 → ℤ) : ℚ :=
  (fun _ : Fin 1 ↦ (-1 : ℚ)) ⬝ᵥ (fun i ↦ (y i : ℚ))

theorem zeroLabel_unbounded (p : ℤ) (q : ℚ) :
    ∃ y, (zeroLabel p).Feasible y ∧ cost y < q := by
  obtain ⟨z, hz⟩ := exists_int_gt (-q)
  refine ⟨fun _ ↦ z, zeroLabel_feasible _ _, ?_⟩
  simpa [cost, dotProduct] using neg_lt.mp hz

/-- Item 3. For each of the two allowed moduli, neither a minimum nor
an infeasibility report is a possible correct output. -/
theorem feasible_TU_without_minimizer :
    ∀ p ∈ ({2, 3} : Set ℤ),
      (zeroLabel p).D.IsTotallyUnimodular ∧
      (zeroLabel p).D.rank < 1 ∧
      (zeroLabel p).Feasible 0 ∧
      ¬ ∃ y, (zeroLabel p).Feasible y ∧
        ∀ z, (zeroLabel p).Feasible z → cost y ≤ cost z := by
  intro p _
  refine ⟨?_, ?_, zeroLabel_feasible _ _, ?_⟩
  · intro k f g _ _
    cases k with
    | zero => exact ⟨1, by simp⟩
    | succ k => exact ⟨0, by simp [zeroLabel]⟩
  · simp [zeroLabel]
  rintro ⟨y, _, hy⟩
  obtain ⟨z, hz, hlt⟩ := zeroLabel_unbounded p (cost y)
  exact hlt.not_ge (hy z hz)

end GroupOptimization.TrimodularIP.Issues
