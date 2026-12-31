import GeneralDeltaIP.FlowBoard.Word
import GeneralDeltaChallenges.FlowBoard

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}


def input (e : Fin g ≃ G) (w : J.Trial) : Value :=
  .pair (.pair ((Atlas.number J.n).bits w.X) ((Atlas.number J.n).bits w.Y))
    (.pair (J.keys w.p) (.pair (.groupIndex e w.a) (.groupIndex e w.b)))

variable {Ω : Type} {F : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {y z : ∀ i, (K i).Word} {A : ∀ i, Atlas (K i).n G} {t b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (K i).n))}
    {W : ∀ i, (K i).Trial} {τ : Ω → ℚ} {d : ∀ i, (K i).Word}

omit [AddCommGroup G] in
theorem pastCode (data : SP F (fun i ↦ (K i).input e))
    (x : SP F (fun i ↦ (Atlas.number (K i).n).bits (X i))) :
    SP F (fun i ↦ .mask (past (X i))) := by
  refine data.snd.snd.fst.fst.snd.len.mask fun _ l j ↦ ?_
  have a := Atlas.Code.test (x.pull l) (v := fun i ↦ i.2) j false
  have b := Atlas.Code.test (x.pull l) (v := fun i ↦ i.2) j true
  exact (a.conj b).neg.iff fun _ ↦ by simp [past,pending,Bool.forall_bool]

omit [AddCommGroup G] in
theorem paidCode {j : ∀ i, Fin (K i).s} (data : SP F (fun i ↦ (K i).input e))
    (x : SP F (fun i ↦ (Atlas.number (K i).n).bits (X i)))
    (key : SP F (fun i ↦ .idx (j i).val)) :
    SP F (fun i ↦ .bit (decide ((K i).paid (X i) (j i)))) := by
  have a := Partition.slotCode (P := fun i ↦ (K i).A (j i))
    (data.fst.fst.get (i := j) key) (pastCode data x)
  exact ((Run.const F 2).le a.card).iff fun _ ↦ Iff.rfl

omit [AddCommGroup G] in
theorem payCode (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i))) :
    SP F (fun i ↦ .vec (K i).s fun j ↦ .bit (decide ((K i).payNow (W i).X (W i).Y j))) := by
  refine data.snd.fst.len.vec fun _ l j ↦ ?_
  have x := paidCode (K := fun i : Steps (fun i ↦ (K i).s) ↦ K i.1)
    (j := fun i ↦ i.2) (data.pull l) (arg.fst.fst.pull l) j
  have y := paidCode (K := fun i : Steps (fun i ↦ (K i).s) ↦ K i.1)
    (j := fun i ↦ i.2) (data.pull l) (arg.fst.snd.pull l) j
  exact (x.neg.conj y).iff fun _ ↦ Iff.rfl

omit [AddCommGroup G] in
theorem tokenCode (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i))) :
    SP F (fun i ↦ (K i).keys ((K i).token (W i).X (W i).Y (W i).p)) := by
  have pay := payCode data arg
  refine data.snd.fst.len.vec fun _ l j ↦ ?_
  have test := (pay.pull l).get (i := fun i ↦ i.2) j
  have p := (arg.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have x := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  exact (test.ite p x).congr fun i ↦ by unfold token; split <;> rfl

theorem liveCode (H : AddSubgroup G) (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i))) (time : SP F (fun i ↦ .rat (τ i)))
    (keys : SP F (fun i ↦ (K i).keys (d i))) :
    SP F (fun i ↦ .mask ((W i).live (d i) H (τ i))) := by
  have pay := payCode data arg
  have rc := rareCode H data time
  refine keys.len.mask fun _ l j ↦ ?_
  have ok := (pay.pull l).get (i := fun i ↦ i.2) j
  have bad := (rc.pull l).mem (i := fun i ↦ i.2) j
  have p := (arg.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have x := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have y := (keys.pull l).get (i := fun i ↦ i.2) j
  exact (bad.neg.conj ((y.eqFin x).conj ((p.eqFin x).conj ok))).iff
    fun _ ↦ by simp [Trial.live]

omit [AddCommGroup G] in
theorem demandCode (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i))) (keys : SP F (fun i ↦ (K i).keys (d i))) :
    SP F (fun i ↦ .integerVector ((W i).demand (d i))) := by
  have x := pastCode data arg.fst.fst
  have y := pastCode data arg.fst.snd
  have a := effectCode data keys
  have b := effectCode data arg.snd.fst
  refine x.len.vector fun E l j ↦ ?_
  have test := ((x.pull l).mem (i := fun i ↦ i.2) j).neg.conj ((y.pull l).mem (i := fun i ↦ i.2) j)
  have expr := (((a.pull l).entry j).addQ ((b.pull l).entry j)).negQ
  exact (test.iteQ expr (Run.zeroQ E)).congr fun i ↦ by
    simp [Trial.demand,past,newAt,effect]

theorem targetCode (hs : ∀ i, F.oracle i = silent)
    (data : SP F (fun i ↦ (K i).input e)) (arg : SP F (fun i ↦ input e (W i))) :
    ISP F (fun i ↦ .groupIndex e (W i).target) := by
  have z := groupMap₂ e (· - ·) arg.snd.snd.snd arg.snd.snd.fst
  refine (netCode hs data (tokenCode data arg)).share hs fun _ l m ↦ ?_
  exact (groupMap₂ e (· - ·) (z.pull l) m).integer (l.silent hs)

end Board

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
