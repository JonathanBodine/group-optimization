import GeneralDeltaIP.TransportPairs.Basic
import GeneralDeltaIP.TransportPlug.Results
import GeneralDeltaIP.TransportDual.Results

/-! # Vertex transport through an arbitrary network -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

theorem dualSeries : DualSeries := dualSeries_of_spec seriesSpec descendDot

theorem dualPlug : DualPlug := dualPlug_of_spec plugSpec

theorem plugPairs : PlugPairs := plugPairs_of_dual dualPlug

theorem seriesPairs : SeriesPairs := by
  intro E F M N _ _ _ _ T Q left right D
  rw [seriesPins]
  exact plugPairs _ _ (left _) (right _)

theorem seriesRepair : SeriesRepair := by
  rintro E F M N _ _ _ _ T Q k r ⟨T',et,pt,ct⟩ ⟨Q',eq,pq,cq⟩
  exact ⟨_,seriesEven T' Q' et eq,seriesPairs T' Q' pt pq,
    (seriesDistance ..).trans (Nat.add_le_add ct cq)⟩

theorem vertexTransfer : VertexTransfer := by
  intro E F M N _ _ _ _ T Q k near even gen
  rw [dualSeries]
  exact seriesRepair _ _ k 0 near ⟨_,even,gen,(distance_self _).le⟩

theorem edgeTransfer : EdgeTransfer := by
  intro E F M N I _ _ _ _ _ T a b p k near
  have good := edgePairs a b p Set.univ
  dsimp only at good
  rw [coeff,Set.compl_univ,Set.image_empty,cut_empty] at good
  exact vertexTransfer _ _ k near good.1 good.2

end GroupOptimization.GeneralDeltaIP.Transport
