import GeneralDeltaIP.Paper6.AritySignCode

/-! # Exact uniform binary-time directed realization at cap one -/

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

open private reduceCode from GeneralDeltaIP.PortBlockProgram.Results

theorem direct (data : Binary src (fun i ↦ RecoverRegular.capSource (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ 1)
    (view : ∀ i, PathTest.IsGraphic (modTwo (Cap.rowSpace (H i)))) :
    ∃ (v : Ω → ℕ) (a z : ∀ i, Fin (k i) → Fin (v i + 1)),
      Binary src (fun i ↦ graph (a i) (z i)) ∧
      ∀ i, Cap.rowSpace (H i) = tension ℚ (a i) (z i) ∧
        finrank ℚ (Cap.rowSpace (H i)) = v i := by
  obtain ⟨A,code,span⟩ := reduceCode (H := H) data.fst data.snd.fst data.snd.snd
    (fun i ↦ le_antisymm (cap i) (Cap.rho_pos _))
  have arg : Binary src (fun i ↦ SignTable.source (A i)) :=
    data.fst.pair (data.snd.fst.pair code)
  obtain ⟨y,c,ok⟩ := Procedure.iff_binary.mp (graphicCode (A := A) arg)
  let d := fun i ↦ (BinaryCode.keys (A i)).card
  have got (i) : ∃ (u w : Fin (k i) → Fin (d i+1)),
      modTwo (Cap.rowSpace (H i)) = tension F u w ∧ y i = withResult (graph u w) := by
    have h := ok i
    unfold graphicAnswer at h
    rw [span] at h
    exact h.resolve_left fun bad ↦ bad.1 (view i)
  choose u w eq enc using got
  have graphBits := (actCongr c enc).snd
  have lift : Computes (binaryEnv src) (fun i y ↦
      ∃ (a z : Fin (k i) → Fin (d i+1)), y = graph a z ∧
        Cap.rowSpace (H i) = tension ℚ a z) := by
    refine Gain.Reading.Core.chooseAct data.fst (graphBits.pair data.snd.snd) fun _ h ↦ ?_
    obtain ⟨a,z,ret,holds⟩ := orient (a := u) (z := w) (H := H) h.fst h.snd cap eq
    exact ⟨_,ret,fun i ↦ ⟨a i,z i,rfl,holds i⟩⟩
  obtain ⟨_,res,spec⟩ := lift
  choose a z out final using spec
  refine ⟨d,a,z,actCongr res out,fun i ↦ ⟨final i,?_⟩⟩
  have dim : d i = finrank F (BinaryCode.space (A i)) :=
    (BinaryCode.basisResult (A i)).2.2.2.trans (rank_eq_finrank_span_row (A i))
  rw [span,finrank_modTwo] at dim
  exact dim.symm

end Path

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
