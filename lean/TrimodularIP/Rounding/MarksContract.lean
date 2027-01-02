import TrimodularChallenges.Marks
import TrimodularIP.Structure.ColorConsequences
import TrimodularIP.Sites.Matrix
import TrimodularIP.Rounding.ByDegree

/-! # Marked-coordinate statements for an arbitrary TU matrix -/

namespace GroupOptimization.TrimodularIP

open Circuits

/-- Pass between the sum in the manuscript and the cardinality of the
hit indices. Positivity and total unimodularity make the readings binary. -/
theorem markedColors : MarkedColors := by
  intro ι κ ρ _ _ _ T X c p ht hp hb hc h1
  have hv := Sites.UnitSpace.of_null ht
  obtain ⟨color,h⟩ := rainbow (X := X) (c := c) hv hb hc hp (by
    intro q hq hpos hnd
    apply h1 q hq hpos
    rw [Marked.sum_eq_card hv hq hpos X]
    exact_mod_cast hnd)
  refine ⟨color, fun q hq hpos he ↦ ?_⟩
  rw [Marked.sum_eq_card hv hq hpos X] at he
  exact h q hq hpos (Int.ofNat_inj.mp he)

theorem noNeighborTriple : NoNeighborTriple := by
  intro ι κ ρ _ _ _ T X ht hb hn q hq hp h3 i
  exact noTripleOfNeighborsOfMark (X := X) (.of_null ht) hb hn hq hp h3 i

theorem cheapPairNeighborhoods : CheapPairNeighborhoods := by
  intro ι κ ρ _ _ _ T X π ht hb hc h1
  exact cheapNeighborhoods (X := X) (c := π) (.of_null ht) hb hc h1

theorem largeIndependentSet : LargeIndependentSet := by
  intro ι _ G h
  exact independentSetViaDegree G h

theorem markSelection : MarkSelection := by
  intro ι κ ρ τ _ _ _ _ _ T X c f ht hb hc h1
  exact selectColorClass (X := X) (c := c) (.of_null ht) hb hc h1 f

end GroupOptimization.TrimodularIP
