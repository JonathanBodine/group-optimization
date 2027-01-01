import GeneralDeltaIP.AstraWalks.ScaleLP
import GeneralDeltaIP.AstraWalks.SampleCode
import GeneralDeltaIP.Paper6.Tolls

/-! # The strong machine for the exact list-or-length alternative -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP NetworkOpt IP
open scoped Classical
open Certificates TrimodularIP.Program TrimodularIP.Margin
  roundingCycles_aux_Bounds Paper.S6.Tolls

namespace ScaleLP

variable {g c : ℕ}

def task (c : ℕ) (i : Job g) : Input :=
  ⟨cycleBudget g c,0,i.n,i.e,i.k,i.G,i.add,i.g,i.D,i.a,⊥,⊥,i.nonneg,i.pos⟩

theorem encode (c : ℕ) {E : Env (Job g)} (a : SP E Job.src) :
    SP E (fun i ↦ (task c i).src) := by
  have t := a.snd.fst.snd.snd.snd.fst
  have mask : SP E (fun i ↦ subgroupInput i.g ⊥) := by
    refine t.len.vec fun _ l j ↦ ?_
    have row := (t.pull l).get (i := fun i ↦ i.2) j
    have val := row.get (i := fun i ↦ i.2) j
    refine (val.eqFin j).iff fun i ↦ ?_
    simp [Toll.mask,Equiv.symm_apply_eq]
  exact ((Run.const E (cycleBudget g c)).both (Run.zero E)).both
    (a.snd.fst.both (a.snd.snd.both (mask.both mask)))

private theorem split (c : ℕ) (i : Job g) (o : Value) (h : (task c i).ok o) :
    ∃ (C : Prop) (v : Value), o = .pair (.bit (decide C)) v ∧
      (C → tollReply i c o) ∧ (¬ C → ∃ U : CycleList i.D.D, v = cyclesInput U ∧
        Light i.D ⊥ (i.a.val 0) (cycleBudget g c) U) := by
  rcases h with ⟨y,eq,cost⟩|⟨U,eq,light⟩
  · exact ⟨True,_,by simpa using eq,fun _ ↦ .inl ⟨y,eq,cost⟩,fun h ↦ (h trivial).elim⟩
  exact ⟨False,cyclesInput U,by simpa using eq,False.elim,fun _ ↦ ⟨U,rfl,light⟩⟩

theorem sample {E : Env (Job g)} (hg : 2 ≤ g) (hc : 1 ≤ c) {out : Job g → Value}
    (arg : Act E Job.src) (code : Act E out) (ok : ∀ i, (task c i).ok (out i)) :
    Solved E (fun i ↦ tollReply i c) := by
  choose C v eq yes no using fun i ↦ split c i (out i) (ok i)
  rw [funext eq] at code
  apply roundingCycles_aux_after (arg.pair code)
  intro F hf _
  have a := Act.arg F hf
  apply roundingCycles_aux_cases a.snd.fst
  · have src := Act.arg (F.on C) (a := fun i : {i // C i} ↦ i.1.src)
      (b' := fun i : {i // C i} ↦ Value.pair (.bit (decide (C i.1))) (v i.1))
      (funext fun i : {i // C i} ↦ congrFun hf i.1)
    exact ⟨_,src.snd,fun i ↦ eq i.1 ▸ yes i.1 i.2⟩
  let Ω := {i // ¬ C i}
  choose U he light using fun i : Ω ↦ no i.1 i.2
  let L (i : Ω) : Lottery g c := ⟨i.1,U i,light i⟩
  have src := Act.arg (F.on fun i ↦ ¬ C i) (a := fun i : Ω ↦ i.1.src)
    (b' := fun i : Ω ↦ Value.pair (.bit (decide (C i.1))) (v i.1))
    (funext fun i : Ω ↦ congrFun hf i.1)
  have payload := src.snd.snd
  rw [funext he] at payload
  have data : Act (F.on fun i ↦ ¬ C i) (fun i ↦ (L i).data) := src.fst.snd.fst.pair payload
  refine ⟨fun i ↦ .pair (.bit false) (cycleCode (L i).result),?_,fun i ↦
    .inr ⟨_,rfl,(L i).thin,certifies _ hg hc (L i).order (L i).thin⟩⟩
  exact mapAct src.fst.fst data (fun B a ↦ (Run.no B).both (Lottery.code (L := L) a))

end ScaleLP

theorem tollLists : TollLists := by
  intro g c hg hc
  obtain ⟨y,hy,ok⟩ := ScaleLP.testForFixedSubgroup_aux_program
  obtain ⟨q,d,b,_,_,run⟩ := roundingCycles_aux_finish
    (Computable.const 0) hy (accept := ScaleLP.Input.ok) ok
  let E := make (@Job.size g) Job.src Job.words
  have arg : Act E Job.src := Act.arg _ rfl
  have inp := mapAct arg.fst arg fun _ ↦ ScaleLP.encode c
  have dim : Time E.N (@Job.size g) := Small.base
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := d (cycleBudget g c,0)) (e := b (cycleBudget g c,0))
    (P := fun i : Job g ↦ (ScaleLP.task c i).ok) inp dim fun i ↦ run (ScaleLP.task c i)
  obtain ⟨_,finish,cert⟩ := ScaleLP.sample hg hc arg code reply
  exact Act.finish (N := Job.size) (src := Job.src) (h := Job.words)
    (accept := fun i : Job g ↦ tollReply i c) finish cert

end GroupOptimization.GeneralDeltaIP.AstraWalks
