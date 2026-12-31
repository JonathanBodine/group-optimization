import GeneralDeltaChallenges.TransportSphere
import GeneralDeltaIP.TransportCaps.Results
import GeneralDeltaIP.TransportCompose.Results
import GeneralDeltaIP.RepairCycle.Results

/-! # Transferring either repair across an annulus with dual incidence data -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

theorem gapTransfer : GapTransfer := gapTransfer_of_series gapSeries

theorem annularTransfer_of_sphere (sphere : SphereDual) (inside : RimGraph)
    (outside : FaceGraph) : AnnularTransfer := by
  rintro E F I _ _ _ m n T a b p k inv ⟨J,_,c,d,q,cert⟩
  refine ⟨edgeTransfer T a b p k,?_⟩
  have exactEntry := (sphere ..).mp cert
  rw [inside,outside] at exactEntry
  have even : EvenMarks (gaps T (cyclic m)) := by
    rintro _ ⟨x,_,rfl⟩
    exact (cycleLaws m).2.1 (marks E _ x)
  have good := edgePairs c d q Set.univ
  dsimp only at good
  rw [coeff,Set.compl_univ,Set.image_empty,cut_empty] at good
  exact gapTransfer T (edgeSide a b p Set.univ) (edgeSide c d q Set.univ)
    (cyclic m) (cyclic n) k inv (cycleLaws m).1 even exactEntry good.1 good.2

end GroupOptimization.GeneralDeltaIP.Transport
