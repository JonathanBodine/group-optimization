import TrimodularIP.Rounding.Neighbors
import TrimodularIP.Sites.Clique

/-! # Discharging the clique hypothesis of Lemma 8.5 with Lemma 5.4 -/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Sites Marked

theorem fourMarkObstruction : NoFourMarkClique :=
  fun hv hi ha he ↦ Clique.noFourMarkClique hv hi ha he

/-- Lemma 8.5 (lem:neighbors), without a separate clique premise. -/
theorem noTripleOfNeighborsOfMark {ι κ : Type} [Fintype ι] [Fintype κ]
    {V : Submodule ℝ (ι → ℝ)} {X : κ → ι} {q : ι → ℤ}
    (hv : UnitSpace V) (h : Marked.Bounded V X)
    (hn : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card ≠ 1)
    (hq : Circuit V q) (hp : 0 ≤ q) (h3 : (indices X q).card = 3) (i : κ) :
    ¬ ∀ j ∈ indices X q, (pairGraph V X (fun _ ↦ True)).Adj i j :=
  noTripleOfNeighbors fourMarkObstruction hv h hn hq hp h3 i

end GroupOptimization.TrimodularIP
