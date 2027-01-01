import GeneralDeltaIP.AstraApprox.Rebuild
import GeneralDeltaIP.BoxClauseCode.Basic
import GeneralDeltaIP.PathGraphic.Results

/-! # Theorem B. Evaluation of the binary image and recovery of its graph. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication PortMinor PortMap
open PortChart (Bin)
open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Margin
open BinaryCode


variable {n r m b k g : ℕ} {L : Rational n} {V W : Space n} {S T : Shore.Family n}

variable {Ω : Type} {src : Ω → Value} {n r a m g : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) ℤ}

theorem parityRow {t : ∀ i, Fin (n i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ .integerVector (t i))) :
    Binary src (fun i ↦ vector fun j ↦ (t i j : Bin)) := by
  refine Binary.map seed (arg.pair (Stable.Box.floorCode seed arg)) fun _ d ↦ ?_
  refine d.fst.len.vec fun _ p j ↦ ?_
  have x := (d.fst.pull p).entry j
  have y := (d.snd.pull p).entry j
  refine (x.eqQ (y.addQ y)).neg.iff fun i ↦ ?_
  simp only [Stable.Box.floor,ZMod.intCast_zmod_eq_zero_iff_dvd,ne_eq]
  rw [← Int.cast_add, Int.cast_inj]
  norm_num
  omega

theorem parityMatrix (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ .integerMatrix (A i))) :
    Binary src (fun i ↦ matrix ((A i).map (Int.castRingHom Bin))) := by
  refine Binary.tab (Act.len arg) ?_
  let d := Binary.arg (fun i : Steps a ↦ src i.1) (fun i ↦ .idx i.2.val)
  have r := d.fst.seq (seed.pull Sigma.fst)
  have m := d.fst.seq (arg.pull Sigma.fst)
  exact parityRow (t := fun i : Steps a ↦ A i.1 i.2) r
    (Binary.map r (m.pair d.snd) fun _ v ↦ v.fst.get (i := fun i ↦ i.2) v.snd)

theorem graphLift (arg : Binary src (fun i ↦ RecoverRegular.capSource (H i)))
    (mat : Binary src (fun i ↦ .integerMatrix (A i)))
    (pre : ∀ i, PathTest.IsGraphic (Binary.rowSpace (A i)) ∧
      beta (Cap.rowSpace (H i)) (Binary.rowSpace (A i)) ≤ g i) :
    Computes (binaryEnv src) (fun i ↦ liftResult (Cap.rowSpace (H i)) (g i)) := by
  let B i := (A i).map (Int.castRingHom Bin)
  have data : Binary src (fun i ↦ SignTable.source (B i)) :=
    arg.fst.pair (arg.snd.fst.pair (parityMatrix arg.fst mat))
  have dim := (indexBound (Act.len mat)).add (indexBound arg.snd.fst)
  obtain ⟨_,_,_,run⟩ := PathTest.graphic
  obtain ⟨y,code,ok⟩ := subroutine data dim fun i ↦ run (B i)
  have got (i) : ∃ u v : Fin (n i) → Fin ((keys (B i)).card + 1),
      Binary.rowSpace (A i) = Subdivision.tension Bin u v ∧
      y i = withResult (PathTest.graph u v) :=
    (ok i).resolve_left (fun h ↦ h.1 (pre i).1)
  choose u v e enc using got
  refine liftCode (g := g) (H := H) (a := u) (z := v) arg (actCongr code enc).snd ?_
  intro i
  have h := (pre i).2
  rw [e] at h
  exact h

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub
