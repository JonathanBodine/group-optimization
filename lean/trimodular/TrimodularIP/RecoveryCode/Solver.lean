import TrimodularIP.RecoveryCode.Positive
import TrimodularIP.RecoveryCode.Empty

/-! # The binary solver on arbitrary admissible unit boxes -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical


structure Request where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  rank : (overQ X.Q).rank = n
  minors : RankMinors X.Q 3

namespace Request

def source (i : Request) := i.X.encoded i.w

def budget (i : Request) := i.m + i.n + i.source.width

def correct (i : Request) := i.X.reply i.w

theorem valid (i : Request) : i.X.Admissible :=
  ⟨full_of_rank i.rank,minors_of_rank i.minors i.rank⟩

theorem sourceWords : Time budget (fun i ↦ i.source.words) := by
  have hm : Time budget Request.m := Small.base.mono fun i ↦ by unfold budget; omega
  have hn : Time budget Request.n := Small.base.mono fun i ↦ by unfold budget; omega
  have row := (hn.add hn).add (.const 1)
  have rhs := (hm.add hm).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  simp only [source,encoded_words]
  exact (mat.add ((rhs.add ((rhs.add row).add (.const 1))).add (.const 1))).add (.const 1)

theorem fullRun (short : TimedCompression) (tests : PaddedTests)
    (mass : WeightOfChargedCircuits) : Computes (binaryEnv source) correct := by
  have a : Binary source source := Act.arg _ rfl
  let C := fun i : Request ↦ i.n = 0
  refine branchAct (C := C) (Act.empty (Act.len a.snd.snd.snd)) ?_ ?_
  · let π := Subtype.val (p := C)
    exact emptyCode (X := fun i ↦ (π i).X) (w := fun i ↦ (π i).w) (a.pull π)
      (fun i ↦ i.property)
  let π := Subtype.val (p := fun i ↦ ¬C i)
  exact positiveCodeFromBox (X := fun i ↦ (π i).X) (w := fun i ↦ (π i).w)
    short tests mass (fun i ↦ (π i).valid) (fun i ↦ Nat.pos_of_ne_zero i.property) (a.pull π)

end Request

theorem solver (short : TimedCompression) (tests : PaddedTests)
    (mass : WeightOfChargedCircuits) : BinarySolver := by
  obtain ⟨y,h,ok⟩ := Request.fullRun short tests mass
  have hs : Time Request.budget (fun i ↦ size i.source) :=
    Request.sourceWords.add (Small.base.mono fun i ↦ Nat.le_add_left ..)
  let D := make Request.budget Request.source Request.sourceWords
  have act : Act D y := Binary.rescale (P := D.pre) h hs
  obtain ⟨q,d,e,r⟩ := Act.finish (N := Request.budget) (src := Request.source)
    (h := Request.sourceWords) (accept := Request.correct) act ok
  exact ⟨q,d,e, fun {m n} X w hr hm ↦ r ⟨m,n,X,w,hr,hm⟩⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
