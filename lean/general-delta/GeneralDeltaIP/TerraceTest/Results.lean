import GeneralDeltaChallenges.TerraceJoins
import GeneralDeltaIP.ReturnStrip.Results
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.Binary.Metric

/-! # Fan tests with an arbitrary apex and repairs after physical pins -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Binary Block PairRepair Relations Exterior ReturnTest
open scoped Classical

theorem test : Terrace.Test := by
  intro s
  obtain ⟨w,prep⟩ := Linkage.prepare (s + (s+1))
  refine ⟨w,?_⟩
  intro E M _ _ k m e price T o fan D _ J _ q inj _ size C card
  have small : Fintype.card ↥(insert o C) ≤ s+1 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right card 1)
  obtain ⟨A,B,dis,off,get⟩ := fan q (merge o C) D inj size small
  obtain ⟨P,sub,same,_,cut⟩ := prep (restrictTo (merge o C) T) D A B q
    (Nat.add_le_add size small) dis off
  rw [← same]
  exact returnFan price T (merge o C) D A B P q inj off (get P sub cut)

theorem pin : Terrace.Pin := by
  rintro E M _ _ T S b ⟨R,even,gen,cost⟩
  refine ⟨center R (Sum.inl '' Sᶜ),fun x hx ↦ even x (cut_le _ _ hx),?_,?_⟩
  · intro D
    have more := gen (Sᶜ ∪ D)
    rw [attainable,Set.image_union,cut_union] at more
    exact more
  exact (distance_inf_le _ _ _).trans cost

end GroupOptimization.GeneralDeltaIP.Terrace
