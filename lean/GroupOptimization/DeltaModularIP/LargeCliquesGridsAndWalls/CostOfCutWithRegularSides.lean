import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

/-- Lemma 7.1 (The cost of a cut with regular sides). Every optimal regular
comparison costs at most 2q on the section and projection at S and has cut
order at most 5q there. -/
theorem costOfCutWithRegularSides {E : Type} [Fintype E] (V : BinarySpace E) (S : Set E)
    (_hsect : Regular (sect V S)) (hproj : Regular (proj V S))
    (V' : BinarySpace E) (hreg : Regular V') (hmin : dsym V V' = sdreg V) :
    let q := conn V S
    dsym (sect V S) (sect V' S) ≤ 2 * q ∧ dsym (proj V S) (proj V' S) ≤ 2 * q ∧
      conn V' S ≤ 5 * q := by
  dsimp only
  rw [conn_eq, conn_eq]
  obtain ⟨a, b, c⟩ := Binary.local_cost_bounds (U := V) (R := V') (X := S) hreg hmin hproj
  exact ⟨a.trans (by omega), b, c.trans (by omega)⟩

end GroupOptimization.DeltaModularIP
end
