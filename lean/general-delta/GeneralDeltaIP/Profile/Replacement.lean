import GeneralDeltaIP.Profile.Transfer

/-! # Exchange preserves the spectrum and minimum cost -/

namespace GroupOptimization.GeneralDeltaIP.Panel

open Binary Cap Saturation

variable {X X' Y : Type} [Fintype X] [Fintype X'] [Fintype Y] {t : ℕ}
    {P : Panel X t} {P' : Panel X' t}

theorem transfer_minimum (Q : Panel Y t) (hr : Regular P.side.space)
    (he : P.profile = P'.profile) :
    regularCost (Trace.glue P'.side Q.side) ≤ regularCost (Trace.glue P.side Q.side) := by
  obtain ⟨U,hU,hmin⟩ := exists_min_cost (Trace.glue P.side Q.side)
  obtain ⟨b,R,S,hR,hS,hs,rfl⟩ := comparison_panels hU
  obtain ⟨hc,hb⟩ := Trace.local_bounds hU hmin hr
  obtain ⟨R',hR',hd⟩ := datum_transfer he hb hR hc
  have hx : Schur.records R.A R.B = Schur.records R'.A R'.B :=
    congrArg (fun d : Datum t b ↦ d.2.1) hd
  have h' : AtMost (R'.join S) 1 := by
    rw [← rho_le_iff, rho, ← spectrum_of_records hR hR' hx hS]
    exact rho_le_iff.mpr hs
  have hreg := regular_modTwo_of_atMost_one h'
  rw [modTwo_join] at hreg
  exact (regularCost_le _ hreg).trans_eq ((cost_of_datum hd Q S).symm.trans hmin)

theorem replacement : Replacement := by
  intro X X' Y _ _ _ t D P P' Q h h' hr hr' he hq
  refine ⟨spectrum_of_records h h' (congrArg Prod.fst he) hq,?_⟩
  rw [modTwo_join,modTwo_join]
  exact le_antisymm (transfer_minimum Q hr' he.symm) (transfer_minimum Q hr he)

end GroupOptimization.GeneralDeltaIP.Panel
