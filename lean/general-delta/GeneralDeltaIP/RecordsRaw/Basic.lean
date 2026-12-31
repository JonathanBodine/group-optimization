import GeneralDeltaChallenges.RecordsRaw
import GeneralDeltaIP.RecordsMajority.Results
import GeneralDeltaIP.RecordsPick.Results
import GeneralDeltaIP.RecordsSeries.Results

/-! # Independent records and separated samples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

theorem pick : Pick := pickOf majority

theorem nextEntry : Next := nextOf pick

theorem chooseSeries : Series := seriesOf nextEntry

theorem rawOf (discard : Trim) (find : Sample) : Raw := by
  intro h m l
  obtain ⟨k,run⟩ := find h (m+2) l
  refine ⟨k,8*h+(m+2),by omega,?_⟩
  intro J _ n P hit bad
  obtain ⟨p⟩ := discard (m := m+2) (h := h) P hit
  let u : Fin m → Fin (m+2) := fun i ↦ i.castSucc.castSucc
  have inc : StrictMono u := fun _ _ ij ↦ ij
  let f : First P h m :=
    ⟨p.row ∘ u,p.col ∘ u,p.above,p.below,
      p.rows.comp (inc.injective.prodMap injective_id),
      p.cols.comp (inc.injective.prodMap injective_id),
      fun i ↦ p.margin _,fun i ↦ p.diag _,fun i j ij ↦ p.upper _ _ (inc ij),
      fun i j ij ↦ p.lower _ _ (inc ij)⟩
  obtain ⟨s⟩ := run _ p bad
  exact ⟨f,⟨s.item,s.different,s.margin,s.distinct,fun i ↦ s.apart (u i),s.rows,
    fun i ↦ s.away (u i),s.opposite,s.equal⟩⟩

end GroupOptimization.GeneralDeltaIP.Records
