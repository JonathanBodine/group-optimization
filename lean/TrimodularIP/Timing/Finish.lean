import TrimodularIP.Timing.Status

/-!
Continuing after a feasible working-vertex reply.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

open Program Short.Basis

variable {Ω : Type*} {E : Env Ω} {I : Ω → TrimodularIP.Instance}
    {U : ∀ i, Mat ℤ (I i).n (I i).n} {x : Ω → Value}

def acceptable (I : TrimodularIP.Instance) (out : Value) :=
  ∃ a, out = Value.ipAnswer (n := I.n) a ∧ I.MinCorrect a

theorem continueAct (solve : UnitBox.BinarySolver) (compress : TimedCompression)
    (u : Act E (fun _ ↦ Seed.seed true))
    (hU : Act E (fun i ↦ .integerMatrix (U i)))
    (hA : Act E (fun i ↦ .integerMatrix ((I i).A * U i)))
    (hb : Act E (fun i ↦ .integerVector (I i).b))
    (hw : Act E (fun i ↦ .integerVector (transformed (U i) (I i).c)))
    (hx : Act E x) (hn : ∀ i, 1 ≤ (I i).n)
    (hu : ∀ i, Normalizes (I i).A (U i))
    (hp : ∀ i, Prepared ((I i).A * U i) (I i).b (transformed (U i) (I i).c) (x i))
    (he : ∀ i, status (x i) ≠ 0) :
    Computes E (fun i ↦ acceptable (I i)) := by
  choose y z d v eq pr ray using fun i ↦ active (hp i) (he i)
  have hr := actCongr hx eq
  have hd := mapAct u (hr.pair hw) fun _ h ↦
    activeCode (d := d) (v := v) (y := y) (z := z) h.fst h.snd
  obtain ⟨a,ha,ok⟩ := solveAtVertex solve compress u hA hb hr.snd hd.snd hn
    (fun i ↦ (hu i).full) (fun i ↦ (hu i).minors) (fun i ↦ (hu i).small)
    (fun i ↦ (hu i).block) pr
  have hout := mapAct u (hU.pair (ha.pair hd.fst)) fun _ h ↦
    restoreCode (U := U) (a := a) (d := d) h.fst h.snd.fst h.snd.snd
  exact ⟨_,hout,fun i ↦ ⟨_,rfl,restore_correct (I := I i) (hu i).unit (ray i) (ok i)⟩⟩

theorem positiveAct (solve : UnitBox.BinarySolver) (compress : TimedCompression)
    (arg : Act E (fun i ↦ (I i).input))
    (hn : ∀ i, 0 < (I i).n)
    (hr : ∀ i, (overQ (I i).A).rank = (I i).n)
    (h : ∀ i, RankMinors (I i).A 3) :
    Computes E (fun i ↦ acceptable (I i)) := by
  have u := seedOfFractions (w := fun i ↦ (I i).c) arg.snd.snd hn
  obtain ⟨o,ho,hp⟩ := inputAct u arg hr h
  choose U x eq hu ok using hp
  have data := actCongr ho eq
  have hx := data.snd.snd.snd
  choose y z he using fun i ↦ hasStatus (ok i)
  let C := fun i ↦ status (x i) = 0
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    mapAct u (actCongr hx he) fun D h ↦ h.fst.fst.eq (Run.zero D)
  refine branchAct test ?_ ?_
  · have us := actOn u C
    have out : Act (E.on C) (fun _ ↦ noResult) :=
      mapAct us us fun D _ ↦ (Run.no D).both (.no D)
    exact ⟨_,out,fun i ↦ ⟨.infeasible,rfl,
      lift_empty (I := I i.1) (hu i.1).unit (stopped (ok i.1) i.2)⟩⟩
  let N := fun i ↦ ¬ C i
  exact continueAct (I := fun i : {i // N i} ↦ I i.val) (U := fun i ↦ U i.val)
    solve compress (actOn u N) (actOn data.fst N) (actOn data.snd.fst N)
    (actOn arg.snd.fst N) (actOn data.snd.snd.fst N) (actOn hx N)
    (fun i ↦ Nat.succ_le_of_lt (hn i.val)) (fun i ↦ hu i.val) (fun i ↦ ok i.val) (fun i ↦ i.2)

end GroupOptimization.TrimodularIP.Short.Translation
