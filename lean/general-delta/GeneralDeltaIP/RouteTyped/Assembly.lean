import GeneralDeltaChallenges.RouteReserve
import GeneralDeltaIP.RouteMain.Results

/-! # Routing one occurrence of every remaining type -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

theorem markRouting_of_separation (sep : MarkSeparation) (shift : ShiftRoots) :
    MarkRouting := by
  intro d t
  obtain ⟨N,select⟩ := sep d
  refine ⟨N + 4*markerBound d + 3*d + t,?_⟩
  intro V I K _ _ _ G C R tag kinds many full ord marked
  obtain ⟨A,B,F,q,cut,sub,size,few,complete,chosen,inj,model,free⟩ :=
    select G C R tag kinds (by omega) full ord marked
  have count : Fintype.card I ≤ markerBound d + Fintype.card (Safe C A) := by
    have eq : {i | ¬ Disjoint (C i) A} = {i | Disjoint (C i) A}ᶜ := rfl
    rw [eq,Set.ncard_compl,Nat.card_eq_fintype_card] at few
    have n : Fintype.card (Safe C A) = {i | Disjoint (C i) A}.ncard := by
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
      rfl
    omega
  have fsize : Fintype.card F ≤ d := (Fintype.card_subtype_le (fun i ↦ i ∈ F)).trans kinds
  have roots : ((A ∩ B) ∪ Set.range q).ncard ≤ markerBound d + d := by
    apply (Set.ncard_union_le _ _).trans
    apply Nat.add_le_add size
    rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]; exact fsize
  refine ⟨A,B,F,q,cut,sub,size,few,complete,chosen,inj,
    shift _ _ _ _ inj (Set.disjoint_left.mpr ?_) (routeAll _ _ _ _ model free ?_)⟩
  · rintro _ hx ⟨k,rfl⟩
    exact (chosen k).2 hx.1
  omega

end GroupOptimization.GeneralDeltaIP.Routing
