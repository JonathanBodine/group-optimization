import GeneralDeltaIP.GridPrepare.Maximal
import GeneralDeltaIP.GridCollect.Results
import GeneralDeltaIP.GridLoop.Results

/-! # Reducing a counterexample to a prepared one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem prepare : Prepare := by
  intro E _ n t b d U X Y P bt exc net bad
  obtain ⟨J,pins,D,del,h⟩ := net.maximal clearLaws
  have off : Disjoint D (⋃₀ P) := Set.disjoint_left.mpr fun _ m hit ↦ del m (.inr hit)
  have few : {C ∈ P | C ⊆ J}.ncard < d := lt_of_not_ge fun many ↦
    bad (collect_full clearLaws bt h.link many)
  have size := net.bundle.toPieces.ncard_shorten J
  have omits := (paddedExclusion n _ (J ∪ D) (paddedExclusion n U J exc).1).2
  exact ⟨_,_,omits,h,by omega,fun yes ↦
    bad (collect_lift clearLaws net.bundle.toPieces pins off yes)⟩

end GroupOptimization.GeneralDeltaIP.Grid
