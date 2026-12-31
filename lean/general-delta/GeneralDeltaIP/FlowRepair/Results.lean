import GeneralDeltaIP.FlowRepair.Realize
import GeneralDeltaIP.FlowRepair.Cover
import GeneralDeltaIP.FlowRepair.Pack
import GeneralDeltaIP.FlowEquality.Results

/-! # Cheap robust cycles force a repair cheaper than the optimal gap -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset
open scoped Classical

theorem cheapRepair : CheapRepair := by
  intro r G _ _
  let _ := Fintype.ofFinite (AddSubgroup G)
  obtain ⟨d,equality⟩ := flowWalkEquality r (Fintype.card G)
  refine ⟨2*d + 6 * Fintype.card G ^ 2,Fintype.card (AddSubgroup G),Fintype.card_pos,?_⟩
  intro J E _ R y t h opt pos big
  obtain ⟨P⟩ := J.reserve t
  by_contra bad
  have rob (H : AddSubgroup G) (sub : P.H ≤ H) (proper : H ≠ ⊤) :
      Instance.Robust R t (2*d + 6 * Fintype.card G ^ 2) H := by
    by_contra no
    exact bad ⟨H,proper,P.rare sub,no⟩
  obtain ⟨U,cheap,away,survive⟩ := P.pool h pos rob
  let π := QuotientAddGroup.mk' P.H
  have surj : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  let _ := Fintype.ofSurjective π surj
  obtain ⟨X,H,size,proper,cut⟩ := equality (R.network U) (R.label U P.H)
    (Fintype.card_le_of_surjective π surj) (R.packed U h)
    (R.missing P U h opt pos big cheap away)
  have sub : P.H ≤ H.comap π := by
    intro x hx
    change π x ∈ H
    have eq : π x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    rw [eq]
    exact H.zero_mem
  have strict : H.comap π ≠ ⊤ := by
    intro eq
    apply proper
    apply top_unique
    intro z _
    obtain ⟨x,rfl⟩ := surj z
    exact show x ∈ H.comap π by rw [eq]; trivial
  obtain ⟨C,escape,safe,ok⟩ := survive _ sub strict _ size
  obtain ⟨W,closed,dis,gain⟩ := Instance.Roots.expansion C P.H ok safe
  exact escape (show π C.gain ∈ H from gain ▸ cut W closed dis)

end GroupOptimization.GeneralDeltaIP.Flow.Tables
