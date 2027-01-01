import GeneralDeltaIP.Paper6.ArityGraphCode
import GeneralDeltaChallenges.Paper6ArityCode
import GeneralDeltaIP.ShoreProgram.Results
import GeneralDeltaIP.ShoreRefine.Results

/-! # The exact graph extraction program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Replication Saturation PortMap DisplayTree Subdivision PathTest
namespace Path

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {k r v : Ω → ℕ}
  {H : ∀ i, Mat ℤ (r i) (k i)} {a z : ∀ i, Fin (k i) → Fin (v i)}

open private productAct from GeneralDeltaIP.PortPanelCode.Results

theorem articulate : Articulate := by
  intro Ω src k r P H data sets pre
  have arg := bitData_iff.mp data
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ S, y = Shore.masks S ∧ Shore.Refinement (Cap.rowSpace (H i)) (P i) S) := by
    refine Gain.Reading.Core.chooseAct arg.fst (arg.snd.pair (bitData_iff.mp sets)) fun _ a ↦ ?_
    obtain ⟨S,out,ok⟩ := Shore.refineCode (H := H) (S := P) a.fst a.snd
      (fun i ↦ ⟨(pre i).2.1,(pre i).2.2.1⟩)
    exact ⟨_,out,fun i ↦ ⟨S i,rfl,ok i⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose S eq fine using spec
  have enc : Binary src (fun i ↦ Shore.masks (S i)) := actCongr code eq
  have good i := Shore.refines _ (pre i).2.1 (pre i).2.2.1 (fine i)
  obtain ⟨p,D,tables,ok⟩ := Shore.compile (S := S) (H := H) data (bitData_iff.mpr enc)
    fun i ↦ (good i).2.1
  let e := fun i ↦ Shore.cells (good i).1
  have phys (i) : ⇑(e i).symm = Shore.physical (S i) := rfl
  have tab := bitData_iff.mp tables
  have read : Computes (binaryEnv src) (fun i y ↦
      ∃ (f : ℕ) (G : PortMap.Panel (k i) (k i * 3) f),
        y = G.encode ∧ panelMatches (D i) (Shore.ports (k i)) (e i) G) := by
    refine Gain.Reading.Core.chooseAct arg.fst (enc.pair tab) fun _ a ↦ ?_
    obtain ⟨f,G,code,spec⟩ := Shore.assemblePanel (S := S) (D := D) (e := e)
      a.fst a.snd phys (fun i ↦ (ok i).1)
    exact ⟨_,code,fun i ↦ ⟨f i,G i,rfl,(spec i).2⟩⟩
  obtain ⟨_,out,result⟩ := read
  choose f G eqG matchesG using result
  have panel : Binary src (fun i ↦ (G i).encode) := actCongr out eqG
  have sound i := present (ok i).2 (phys i) (matchesG i) (pre i).1
    ((good i).2.2 _ (pre i).2.2.2)
  have prod := productAct arg.fst panel.fst arg.snd.snd panel.snd.snd.fst
  have input : Binary src (fun i ↦ RecoverRegular.capSource (H i * (G i).X)) :=
    arg.fst.pair (panel.fst.pair prod)
  obtain ⟨v,a,z,dir,holds⟩ := direct (H := fun i ↦ H i * (G i).X)
    input (fun i ↦ (sound i).1) (fun i ↦ (sound i).2)
  refine ⟨S,p,D,v,a,z,bitData_iff.mpr (enc.pair (tab.pair dir)),fun i ↦ ?_⟩
  have eq := holds i
  rw [forward _ _ _ (matchesG i) (H i),phys] at eq
  exact ⟨fine i,(good i).1,(ok i).2,(ok i).1,eq.1,eq.2⟩

end Path

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
