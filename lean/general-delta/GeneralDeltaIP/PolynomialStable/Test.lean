import GeneralDeltaChallenges.PolynomialStable
import GeneralDeltaIP.LabelBranch.Results
import GeneralDeltaIP.BitPrograms.Results
import GeneralDeltaIP.BlockSupply.Shift

/-! # Testing candidates after restrictions and fixed choices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

theorem Checkable.fixed {n : ℕ} {L : Finset (Fin n) → Prop} (h : Checkable g d L)
    (A : Finset (Fin n)) : Checkable g d (fun Y => L (A ∪ Y)) := by
  obtain ⟨l,a,hs,hd,hl⟩ := h
  exact .test _ a hs (hd.fixed A) fun _ => hl _

theorem Tests.apply (h : Tests src L) {J : Type} {z : J → Value} (π : J → Ω)
    (base : Binary z (fun i => src (π i))) {X : ∀ i, Finset (Fin (n (π i)))}
    (hx : Binary z (fun i => (Numbering.fin (n (π i))).bits (X i))) :
    Binary z (fun i => .bit (decide (L (π i) (X i)))) :=
  (base.pair hx).seq ((bitData_iff.mp h).pull fun i => ⟨π i,X i⟩)

theorem Tests.seq (h : Tests src L) {J : Type} {z : J → Value} (π : J → Ω)
    (base : Binary z (fun i => src (π i))) : Tests z (fun i => L (π i)) := by
  have key := Binary.arg (fun i : Σ i, Finset (Fin (n (π i))) => z i.1)
    (fun i => (Numbering.fin (n (π i.1))).bits i.2)
  exact bitData_iff.mpr (h.apply (fun i => π i.1) (key.fst.seq (base.pull Sigma.fst)) key.snd)

theorem Tests.fixed (h : Tests src L) (seed : Binary src (fun _ => Seed.seed true))
    {P : ∀ i, Finset (Fin (n i))}
    (hp : Binary src (fun i => (Numbering.fin (n i)).bits (P i))) :
    Tests src (fun i Y => L i (P i ∪ Y)) := by
  have key := Binary.arg (fun i : Σ i, Finset (Fin (n i)) => src i.1)
    (fun i => (Numbering.fin (n i.1)).bits i.2)
  apply bitData_iff.mpr
  apply h.apply Sigma.fst key.fst (X := fun i => P i.1 ∪ i.2)
  exact Binary.map (key.fst.seq (seed.pull Sigma.fst))
    ((key.fst.seq (hp.pull Sigma.fst)).pair key.snd) fun _ d => unionCode d.fst d.snd

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial
