import GeneralDeltaChallenges.WallGraphPatch
import GeneralDeltaIP.WallGraphArrest.Results
import GeneralDeltaIP.WallGraphExterior.Results
import GeneralDeltaIP.WallGraphFrame.Results
import GeneralDeltaIP.WallGraphSeal.Results
import GeneralDeltaIP.WallGraphTranslate.Results

/-! # A large protected patch with only short bridges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem quiet_of_plot (slots : Plot) : Quiet := by
  intro p l
  obtain ⟨g₀,pack⟩ := slots (exteriorSize p) (spacing p) l
  let g := 2*(g₀ + spacing p + 2) + 1
  obtain ⟨h₀,find⟩ := clearFrame p g
  refine ⟨h₀ + 2*spacing p,?_⟩
  intro h high M V _ _ a b X miss W
  obtain ⟨C⟩ := saturate a b X h W p miss (by omega)
  obtain ⟨t,first,last,ok⟩ := find a b X h W C (by omega)
  obtain ⟨R,copy⟩ := translate a b X h W g t t (by unfold g; omega) (by unfold g; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨avoid,Y,thin,joined⟩ := exteriorSupport a b X h W p C t g R copy first last ok
  obtain ⟨i,blocks,bounds⟩ :=
    pack a b X h g t W R (by unfold g; omega) (by omega) copy
  let T := exterior W C t g
  let A := (Set.range W.nodes ∪ T)ᶜ
  have apart : Disjoint A T := Set.disjoint_left.mpr fun _ ha ht ↦ ha (.inr ht)
  have safe : Disjoint (Set.range R.nodes) (A ∪ T) := by
    apply Set.disjoint_left.mpr
    rintro v hv (ha | ht)
    · exact ha (.inl (copy.sub hv))
    exact Set.disjoint_left.mp avoid hv ht
  obtain ⟨k,D,K,sub,size,blocked⟩ := arrest a b X g R _ A T Y _ p miss
    (by unfold g; omega) blocks safe apart thin joined (by rw [Fintype.card_fin]; exact le_rfl)
  rw [Fintype.card_fin] at size
  exact ⟨D,i k,size,(bounds k).1,(bounds k).2,
    sealPatch a b X h W p C t g _ D K ok ((blocks.1 k).trans copy.sub)
      (safe.mono (blocks.1 k) sub) blocked⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
