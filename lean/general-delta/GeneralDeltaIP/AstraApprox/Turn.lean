import GeneralDeltaIP.AstraApprox.Restrict

/-! # Theorem B. One uniform decision procedure on arbitrary minors. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Route

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication Cuts
open TrimodularIP.Margin TrimodularIP.Program GroupConstrainedIP.Certificates
open PortChart (Bin)


variable {n : ℕ} {K : Type} [Field K] {U : Submodule K (Fin n → K)}

inductive Turn (u : Request) (s : Position u.n)
  | stop (z : Value) (ok : Hub.finalFrame (s.minor u.L)
      (defect (s.minor u.L) (s.minor u.V)) z)
  | split (X : Finset (Fin s.m)) (p q : Bool)
      (ok : Sharp (s.minor u.L) (s.minor u.V) X p q)

variable {u : Request} {s : Position u.n}

def Turn.encode : Turn u s → Value
  | .stop z _ => .pair (.bit false) z
  | .split X p q _ => .pair (.bit true) (.pair (.mask X) (.pair (.bit p) (.bit q)))

structure Context where
  u : Request
  s : Position u.n

def Context.input (i : Context) := Value.pair i.u.src i.s.encode

theorem routine :
    ∃ T : ∀ i : Context, Turn i.u i.s,
      Binary Context.input (fun i ↦ (T i).encode) := by
  have arg : Binary Context.input Context.input := Act.arg _ rfl
  let H (i : Context) := i.u.H
  let A (i : Context) := i.u.T.map (Int.castRingHom Bin)
  have mat : Binary Context.input (fun i ↦ BinaryCode.matrix (A i)) :=
    Hub.parityMatrix (A := fun i : Context ↦ i.u.T) arg.fst.fst.fst arg.fst.snd
  have bin : Binary Context.input (fun i ↦ SignTable.source (A i)) :=
    arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair mat)
  have red : Computes (binaryEnv Context.input) (fun i z ↦
      ∃ (d : ℕ) (M : Matrix (Fin d) (Fin i.s.m) ℤ)
        (B : Matrix (Fin i.s.free.card) (Fin i.s.m) Bin),
        z = .pair (OddPivot.input M) (BinaryCode.matrix B) ∧
        Cap.rowSpace M = i.s.minor i.u.L ∧ BinaryCode.space B = i.s.minor i.u.V) := by
    refine Gain.Reading.Core.chooseAct arg.fst.fst.fst
      ((arg.fst.fst.snd.pair bin).pair arg.snd) fun _ a ↦ ?_
    obtain ⟨d,M,B,code,ok⟩ := restrictPair (H := H) (A := A) (s := Context.s)
      a.fst.fst a.fst.snd a.snd
    exact ⟨_,code,fun i ↦ ⟨_,M i,B i,rfl,ok i⟩⟩
  obtain ⟨_,code,spec⟩ := red
  choose d M B eq m b using spec
  have data : Binary Context.input (fun i ↦
      .pair (OddPivot.input (M i)) (BinaryCode.matrix (B i))) := actCongr code eq
  have reg (i) : Regular (BinaryCode.space (B i)) := by
    rw [b]
    exact Replication.regular _ (segmentRegular i.s.free true ⟨_,i.u.T,i.u.tu,rfl⟩)
  have seed := arg.fst.fst.fst
  obtain ⟨y,out,ok⟩ := Procedure.iff_binary.mp (process (H := M) (A := B)
    (seed.pair data.fst) (seed.pair (data.fst.fst.pair data.snd)) reg (fun i ↦ i.s.pos))
  have shape (i : Context) : ∃ t : Turn i.u i.s, y i = t.encode := by
    have v := ok i
    rw [m,b] at v
    rcases v with ⟨z,h,e⟩|⟨X,p,q,h,e⟩
    · exact ⟨.stop z h,e⟩
    exact ⟨.split X p q h,e⟩
  choose T enc using shape
  exact ⟨T,out.congr enc⟩

/-- Fix one program evaluated on the instance and the two label arrays.
All coordinates in a factor use the same decision at this node. -/
def turn (u : Request) (s : Position u.n) := routine.choose ⟨u,s⟩

theorem turnCode {Ω : Type} {src : Ω → Value} {u : Ω → Request}
    {s : ∀ i, Position (u i).n} (arg : Binary src (fun i ↦ (u i).src))
    (pos : Binary src (fun i ↦ (s i).encode)) :
    Binary src (fun i ↦ (turn (u i) (s i)).encode) :=
  (arg.pair pos).seq (routine.choose_spec.pull (fun i ↦ ⟨u i,s i⟩))

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Route
