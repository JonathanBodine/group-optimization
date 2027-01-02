import GroupOptimization.DeltaModularIP.Shared.Separation.Side

/-! # Local data of an optimal comparison travel with the input panel -/

namespace GroupOptimization.DeltaModularIP.Shared.Panel

open Binary Cap Saturation Trace Schur

variable {X X' Y : Type} {t b D : ℕ} {P : Panel X t} {P' : Panel X' t}
    {Q : Panel Y t} {R : Panel X b} {R' : Panel X' b}

theorem candidates_eq (he : P.profile = P'.profile) (hb : b ≤ 4 * t) :
    P.candidates b = P'.candidates b :=
  congrFun (congrArg Prod.snd he) ⟨b,Nat.lt_succ_of_le hb⟩

theorem datum_transfer (he : P.profile = P'.profile) (hb : b ≤ 4 * t)
    (hr : R.Bounded 1) (hc : codimSum P.side.privateSpace R.side.privateSpace ≤ t) :
    ∃ R' : Panel X' b, R'.Bounded 1 ∧ P.datum R = P'.datum R' := by
  have hm : P.datum R ∈ P.candidates b := ⟨R,hr,hc,rfl⟩
  rw [candidates_eq he hb] at hm
  obtain ⟨R',hr',_,hd⟩ := hm
  exact ⟨R',hr',hd.symm⟩

variable [Fintype X] [Fintype X'] [Fintype Y]

theorem spectrum_of_records (h : P.Bounded D) (h' : P'.Bounded D)
    (he : records P.A P.B = records P'.A P'.B) (hq : Q.Exterior) :
    spectrum (P.join Q) = spectrum (P'.join Q) := by
  refine Display.spectrum_eq ?_ ⟨1,P.unit_minor Q hq⟩
  exact schurTransfer _ _ _ _ _ h.1 h'.1 he

theorem cost_of_datum (hd : P.datum R = P'.datum R') (Q : Panel Y t) (S : Panel Y b) :
    codimSum (Trace.glue P.side Q.side) (Trace.glue R.side S.side) =
    codimSum (Trace.glue P'.side Q.side) (Trace.glue R'.side S.side) := by
  have hc := costIdentity P.side Q.side R.side S.side
  have hc' := costIdentity P'.side Q.side R'.side S.side
  simp only [datum,Prod.mk.injEq] at hd
  rw [hd.1,hd.2.2] at hc
  exact Nat.add_right_cancel (hc.trans hc'.symm)

/-- Every regular comparison can be displayed with a bounded left panel
and a fixed exterior. Its trace width is its actual cut order. -/
theorem comparison_panels {U : Submodule (ZMod 2) (X ⊕ Y → ZMod 2)} (hu : Regular U) :
    ∃ (b : ℕ) (R : Panel X b) (S : Panel Y b), R.Bounded 1 ∧ S.Exterior ∧
      AtMost (R.join S) 1 ∧ Trace.glue R.side S.side = U := by
  obtain ⟨L,hL,hU⟩ := hu.exists_lift
  obtain ⟨h,hx,_⟩ := Separation.of_cap_one hL
  obtain ⟨R,S,he,hs,hR,_⟩ := Separation.coordinates L _ h (Separation.rank_eq L)
  refine ⟨_,R,S,R.bounded S he (by rwa [hR]) (by rwa [hs]),he,by rwa [hs],?_⟩
  rw [← modTwo_join,hs,hU]

end GroupOptimization.DeltaModularIP.Shared.Panel

/-! # Exchange preserves the spectrum and minimum cost -/

namespace GroupOptimization.DeltaModularIP.Shared.Panel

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

theorem replacement :
    ∀ {X X' Y : Type} [Fintype X] [Fintype X'] [Fintype Y] {t D : ℕ}
      (P : Panel X t) (P' : Panel X' t) (Q : Panel Y t),
      P.Bounded D → P'.Bounded D → Regular P.side.space → Regular P'.side.space →
      P.profile = P'.profile → Q.Exterior →
        spectrum (P.join Q) = spectrum (P'.join Q) ∧
        regularCost (modTwo (P.join Q)) = regularCost (modTwo (P'.join Q)) := by
  intro X X' Y _ _ _ t D P P' Q h h' hr hr' he hq
  refine ⟨spectrum_of_records h h' (congrArg Prod.fst he) hq,?_⟩
  rw [modTwo_join,modTwo_join]
  exact le_antisymm (transfer_minimum Q hr' he.symm) (transfer_minimum Q hr he)

end GroupOptimization.DeltaModularIP.Shared.Panel
