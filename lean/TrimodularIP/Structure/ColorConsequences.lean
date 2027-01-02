import TrimodularIP.Rounding.Selection
import TrimodularIP.Rounding.CliqueBound
import TrimodularIP.Representatives.Marked

/-!
# Discharging the coloring and clique hypotheses in Section 8
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Nonempty τ]
  {V : Submodule ℝ (ι → ℝ)} {X : κ → ι} {c : (ι → ℝ) →ₗ[ℝ] ℝ}

theorem rainbow : RainbowLemma := rainbowColoring coloringSwitchMarks

theorem cheapNeighborhoods
    (hv : UnitSpace V) (h : Marked.Bounded V X) (hc : Price V c)
    (h1 : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card = 1 → 10^30 ≤ c (realVec q)) :
    LocallyBipartite (cheapGraph V X c) :=
  bipartiteNeighborhoods fourMarkObstruction coloringSwitchMarks hv h hc h1

theorem selectColorClass
    (hv : UnitSpace V) (h : Marked.Bounded V X) (hc : Price V c)
    (h1 : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card = 1 → 1 < c (realVec q))
    (f : τ → κ) :
    ∃ (A : Finset τ) (J : Finset κ), A.Nonempty ∧ J = A.image f ∧
      Real.sqrt ((Fintype.card τ : ℝ) * Real.log (2 * Fintype.card τ)) ≤ 48 * A.card ∧
      (∀ q, Circuit V q → 0 ≤ q → (indices X q : Set κ) ⊆ J →
        (indices X q).card = 2 → 1 / 10^13 ≤ c (realVec q)) ∧
      (∀ q, Circuit V q → 0 ≤ q → (indices X q : Set κ) ⊆ J →
        (indices X q).Nonempty → eta ≤ c (realVec q)) :=
  colorClassSelection fourMarkObstruction coloringSwitchMarks hv h hc h1 f

end GroupOptimization.TrimodularIP
