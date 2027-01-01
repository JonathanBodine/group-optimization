import GeneralDeltaIP.AstraPacking.Prime
import GeneralDeltaIP.AstraPacking.CornerEstimate

/-! # Theorem 17.3. Fractional packings of labelled words

Descend in the sum of group order and spectrum size. Two bent sides
force a strictly smaller spectrum after projection, while any straight
side is priced linearly on an entire coordinate section. Orient all
edges of a large packing toward a sink and use its three bag estimates.
-/

namespace GroupOptimization.GeneralDeltaIP.AstraPacking

theorem words : Words := by
  have bound := Word.wordBound (Word.allBooks (Word.cornerReduction Word.Patterns.corners))
  exact ⟨bound,Word.primeBound bound⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking
