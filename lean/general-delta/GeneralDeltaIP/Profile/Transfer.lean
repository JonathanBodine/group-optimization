import GeneralDeltaChallenges.Replacement
import GeneralDeltaIP.Trace.Cost
import GeneralDeltaIP.TraceLocal.Results
import GeneralDeltaIP.Separation.Basic
import GeneralDeltaIP.Separation.Relabel
import GeneralDeltaIP.Record.Basic
import GeneralDeltaIP.Schur.Basic
import GeneralDeltaIP.Regularity.Lift

/-! # Local data of an optimal comparison travel with the input panel -/

namespace GroupOptimization.GeneralDeltaIP.Panel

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

end GroupOptimization.GeneralDeltaIP.Panel
