import GeneralDeltaIP.PureWire.Basis
import GeneralDeltaIP.PotentialStep.Restriction
import GeneralDeltaIP.PotentialCopies.Results

/-! # Closure of pure wirings

Pulling back the empty regular core leaves it empty. Duplicating an
arbitrary coordinate therefore always takes the subdivision case.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Gain

theorem pureRestriction : PureRestriction := by
  intro q A N h T fit F
  obtain ⟨V, t, D, rep, gr, pack⟩ := pure_of_fit fit
  obtain ⟨U, s, E, π, f, contract⟩ := wireQuotient D F
  refine PureWire.fit ⟨U, s, E, ?_, wireGround D F E π f gr,
    packingContraction D.graph E.graph π contract q (pack.mono (subset_univ _))⟩
  simpa [Wiring.keep] using wireRestriction D F E π f T ∅ rep

theorem pureCopies : PureCopies := by
  intro q
  refine copyStep _ ?_ ?_ ?_
  · intro N h T fit σ hs
    obtain ⟨A, fit⟩ := fit
    obtain ⟨V, t, D, rep, gr, pack⟩ := pure_of_fit (T := T) fit
    obtain ⟨graph, ground⟩ := Wiring.same_links (D := D) (E := Wiring.Orientation.orient D σ)
      (A := A) rfl (Wiring.Orientation.links D σ)
    exact ⟨A, PureWire.fit ⟨V, t, _, Wiring.Orientation.represents rep hs,
      ground gr, graph ▸ pack⟩⟩
  · intro N h T fit e
    obtain ⟨A, fit⟩ := fit
    obtain ⟨V, t, D, rep, gr, pack⟩ := pure_of_fit (T := T) fit
    obtain ⟨graph, ground⟩ := Wiring.same_links (D := D) (E := Wiring.Orientation.rename D e)
      (A := A) rfl (Wiring.Orientation.rename_links D e)
    refine ⟨A, PureWire.fit ⟨V, t, Wiring.Orientation.rename D e, ?_, ground gr,
      graph ▸ pack⟩⟩
    simpa using Wiring.Orientation.rename_represents rep e
  intro N h T fit i
  obtain ⟨A, fit⟩ := fit
  obtain ⟨V, t, D, rep, gr, pack⟩ := pure_of_fit (T := T) fit
  refine ⟨2*A+1, PureWire.fit ⟨V ⊕ Bool, inferInstance, D.divide i, ?_, divideGround D i gr,
    subdivisionPacking D.graph _ _ (divideGraph D i) q pack⟩⟩
  simpa using divideSpace D T ∅ rep i (notMem_empty _)

end GroupOptimization.GeneralDeltaIP.Flow
