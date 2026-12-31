import GeneralDeltaChallenges.RecordsRaw
import GeneralDeltaIP.RecordsGap.Results

/-! # Removing records near a corner while preserving the order -/

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Function
open scoped Classical

theorem trim : Trim := by
  rintro J n h m P ⟨u,v,T,B,rows,cols,diag,upper,lower⟩
  let bad := {i | ∃ a, v i a ∈ corners n h}
  choose! a hit using (show ∀ i ∈ bad, ∃ a, v i a ∈ corners n h from fun _ hi ↦ hi)
  have bound : bad.ncard ≤ 8*h := by
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun i ↦ v i (a i)) hit ?_) margins
    intro i _ j _ eq
    exact congrArg Prod.fst (cols (show uncurry v (i,a i) = uncurry v (j,a j) from eq))
  have total := Set.ncard_add_ncard_compl bad
  rw [Nat.card_fin] at total
  obtain ⟨D,sub,size⟩ := Set.exists_subset_card_eq (show m ≤ badᶜ.ncard by omega)
  have card : D.toFinset.card = m := by rwa [← Set.ncard_eq_toFinset_card']
  let e := D.toFinset.orderEmbOfFin card
  refine ⟨⟨u ∘ e, v ∘ e, T, B, ?_, ?_, ?_, fun i ↦ diag (e i),
    fun i j lt ↦ upper _ _ (e.strictMono lt), fun i j lt ↦ lower _ _ (e.strictMono lt)⟩⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have same : (e i,b) = (e j,c) := rows eq
    exact Prod.ext (e.injective (congrArg Prod.fst same)) (Prod.mk.inj same).2
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have same : (e i,b) = (e j,c) := cols eq
    exact Prod.ext (e.injective (congrArg Prod.fst same)) (Prod.mk.inj same).2
  · intro i b
    have mem : e i ∈ D := Set.mem_toFinset.mp (D.toFinset.orderEmbOfFin_mem card i)
    by_contra near
    exact sub mem ⟨b,near⟩

end GroupOptimization.GeneralDeltaIP.Records
