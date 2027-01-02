import Challenges.DeltaModularIP.Shared.WorkingSquares
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoxGrid.BoxSeries
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.GridBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology
open Shared in
/-- Lemma D.25 (Width of grids). At n ≥ 23(w + 1) the cut space of the n by n grid
has branch-width greater than w. So does every projection onto X containing a set Y
whose projection is the cut space of a graph H with that grid minor. The functions
a,b give the ends of H's edges. A grid of side n has n − 1 unit squares per side. -/
theorem widthOfGrids (w : ℝ) (n : ℕ) (hw : 0 ≤ w) (hn : 23 * (w + 1) ≤ n) :
    let k := n - 1
    w < branchWidth (cut (Deep.start k) (Deep.finish k)) ∧
    ∀ {E U : Type} [Fintype E] [Fintype U] (V : BinarySpace E) (Y : Set E) (a b : Y → U),
      proj V Y = cut a b → HasGridMinor a b k →
      ∀ X : Set E, Y ⊆ X → w < branchWidth (proj V X) := by
  let k := n - 1
  have size (b : ℕ) (hb : k ≤ 6 * b) : w < b := by
    have bound : (n : ℝ) ≤ 6 * (b : ℝ) + 1 := by
      exact_mod_cast (show n ≤ 6 * b + 1 by omega)
    linarith
  have grid : cut (Deep.start k) (Deep.finish k) = Grid.gradient k := by
    have eq : Grid.difference k = Clique.cuts (Deep.start k) (Deep.finish k) :=
      LinearMap.ext fun p ↦ funext (Grid.GridBasis.value p)
    exact congrArg LinearMap.range eq.symm
  change w < branchWidth (cut (Deep.start k) (Deep.finish k)) ∧ _
  constructor
  · rw [branchWidth_eq, grid]
    exact size _ (Grid.branch_lower k)
  intro E U _ _ V Y a b hY model X sub
  obtain ⟨A, apart, live, tied, bridge⟩ := model
  have distinct : BoxGrid.Distinct (Deep.start k) (Deep.finish k) := by
    refine ⟨Grid.GridBasis.different, ?_⟩
    intro i j h
    apply Grid.GridBasis.distinguish
    intro p
    change (Deep.start k i = Deep.start k j ∧ Deep.finish k i = Deep.finish k j) ∨
      (Deep.start k i = Deep.finish k j ∧ Deep.finish k i = Deep.start k j) at h
    have value (e) : Grid.difference k p e = p (Deep.start k e) + p (Deep.finish k e) :=
      Grid.GridBasis.value p e
    rw [value, value]
    rcases h with ⟨u, v⟩ | ⟨u, v⟩
    · rw [u, v]
    rw [u, v, add_comm]
  have project : HasMinor (proj V X) (proj V Y) := by
    have read : Replication.copies (proj V X) (Set.inclusion sub) = proj V Y :=
      Replication.copies_comp V Subtype.val (Set.inclusion sub)
    rw [← read]
    exact Shared.Minor.refl.has.read_inj (Set.inclusion_injective sub)
  rw [hY] at project
  rw [branchWidth_eq]
  refine size _ (Grid.lowerBounds (proj V X) k ?_).2
  rw [← grid]
  exact project.trans (BoxGrid.branchMinor a b (Deep.start k) (Deep.finish k) A distinct apart
    live tied bridge)

end GroupOptimization.DeltaModularIP
end
