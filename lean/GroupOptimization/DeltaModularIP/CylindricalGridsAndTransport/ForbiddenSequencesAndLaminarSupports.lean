import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Laminar.Collapse
import Mathlib.Analysis.Convex.GaugeRescale

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

/-- Lemma 9.3 (Forbidden sequences and laminar supports). For every function h with
h(ρ) ≥ 2 there is a bound c. A binary matrix with at least one column has laminar distance
at most c if, for each ρ ≤ c, no matrix within rank ρ has a forbidden sequence of length h(ρ). -/
theorem forbiddenSequencesAndLaminarSupports (h : ℕ → ℕ) (hh : ∀ ρ, 2 ≤ h ρ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (A : J → Bits I),
      (∀ ρ ≤ c, ∀ B, rowRank (A-B) Set.univ ≤ ρ → ¬ forbidden B (h ρ)) →
      lmdLE A Set.univ c := by
  exact Shared.Laminar.exclusion h hh

end GroupOptimization.DeltaModularIP.Disk
end
