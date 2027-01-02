import GroupOptimization.DeltaModularIP.Shared.Shore.Route
import GroupOptimization.DeltaModularIP.Shared.Terminals.PriceProducts
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Comparison

/-! # Computing the terminal description on every signed factor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem attach (t h : ℕ) : Process (target t h) (found t h) := by
  intro Ω src z n L units dim data ok
  choose R rep dist using ok
  have run := liftProcess (report (qBound t)) h (L := R) units dim data rep
  exact bitRun_iff.mpr ((bitRun_iff.mp run).mono fun i _ hR ↦
    ⟨R i,hR,dist i,spectrum _ _ _ _ _ (rep i)⟩)

theorem find :
    ∀ D a, Gain.ConvertAt (Gain.closeDisplay a) (found (level D a) (level D a)) D := by
  intro D a
  apply Gain.Cut.compile
  let Ω := Gain.Cut.Source (Gain.closeDisplay a) D
  let src := fun i : Ω ↦ i.input
  let t := level D a
  have arg : Binary src src := Act.arg _ rfl
  have first : Procedure src (fun i ↦ target t t i.n (Cap.rowSpace i.H)) := by
    obtain ⟨q,d,e,run⟩ := signedProgram D a
    exact ⟨q,d,e,fun i ↦ run i.H i.z i.full i.cap i.valid⟩
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp first
  exact bitRun_iff.mp (attach t t (src := src) (n := fun i ↦ i.n)
    (L := fun i ↦ Cap.rowSpace i.H) (z := y)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst)
    (bitData_iff.mpr code) ok)

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # Strongly polynomial signed comparison from arbitrary generators -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

theorem strongOfBits :
    ∀ D a (P : Gain.Encoding), Gain.ConvertAt (Gain.closeDisplay a) P D → Strong D a P := strongOfBitsOf shorten

theorem comparison :
    ∀ D a, ∃ K, Strong D a (specification K) := by
  intro D a
  let t := level D a
  obtain ⟨q,d,e,run⟩ := strongOfBits D a _ (find D a)
  refine ⟨limit t t,q,d,e,?_⟩
  intro r n H cap near
  obtain ⟨time,y,exec,calls,steps,bits,ans⟩ := run H cap near
  exact ⟨time,y,exec,calls,steps,bits,finish t t _ _ _ ans⟩

theorem uniform :
    ∀ D : ℕ, 1 ≤ D → ∃ (K : ℕ) (q : ICode) (d e : ℕ),
      ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ), Cap.rho (Cap.rowSpace H) ≤ D →
      Runs q d e (r+n) (RecoverRegular.capSource H) (specification K n (Cap.rowSpace H)) := by
  intro D pos
  obtain ⟨a,dist⟩ := boundedDistance D pos
  obtain ⟨K,q,d,e,run⟩ := comparison D a
  exact ⟨K,q,d,e,fun H cap ↦ run H cap (dist _ (Cap.rho_le_iff.mp cap))⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # Recovering the row generators selected by the orientation bit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates
open private dualInput from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

theorem readFrame :
    ∀ q, Readable (reported q) := by
  intro q Ω src n L z units dim data ok
  choose p F aux valid eq supplied enc using ok
  have arg := (bitData_iff.mp data).congr enc
  let H (i) := Gain.stack (F i).M (F i).P
  have mat : Binary src (fun i ↦ .integerMatrix (H i)) :=
    Gain.stackCode (H := fun i ↦ (F i).M) (K := fun i ↦ (F i).P)
      (bitData_iff.mp units) arg.snd.fst.snd.snd.fst arg.snd.fst.snd.snd.snd
  have build : Computes (binaryEnv src) (fun i y ↦
      ∃ K : Matrix (Fin (n i)) (Fin (n i)) ℤ, y = OddPivot.input K ∧
        Cap.rowSpace K = dual (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct (bitData_iff.mp units)
      ((bitData_iff.mp dim).pair mat) fun _ a ↦ ?_
    obtain ⟨K,out,spec⟩ := dualInput (H := H) a
    exact ⟨_,out,fun i ↦ ⟨K i,rfl,spec i⟩⟩
  obtain ⟨_,code,spec⟩ := build
  choose K repr space using spec
  have dualCode : Binary src (fun i ↦ OddPivot.input (K i)) := actCongr code repr
  let y (i) := if p i then Value.integerMatrix (K i) else Value.integerMatrix (H i)
  have out : Binary src y := Binary.map (bitData_iff.mp units)
    (arg.fst.pair (dualCode.snd.pair mat)) fun _ a ↦ a.fst.ite a.snd.fst a.snd.snd
  have recover (i) : ∃ r : ℕ, ∃ A : Matrix (Fin r) (Fin (n i)) ℤ,
      y i = .integerMatrix A ∧ Cap.rowSpace A = L i := by
    have base : Cap.rowSpace (H i) = polar (p i) (L i) :=
      (Gain.Complement.stack_space _ _).trans (eq i).symm
    cases side : p i
    · exact ⟨_,H i,by simp [y,side],by simpa [side,polar] using base⟩
    exact ⟨_,K i,by simp [y,side],by rw [space,base,side]; simp [polar]⟩
  choose r A rep span using recover
  exact ⟨r,A,bitData_iff.mpr (out.congr rep),span⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # From individual signed factors and gain splitting to the IP theorem -/

