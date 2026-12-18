import GroupOptimization.CongruencySubmodular.Offers.Batch
import GroupOptimization.CongruencySubmodular.Offers.Input
import GroupOptimization.Minimization.Seed.PotentialUniform

noncomputable section
namespace GroupOptimization.GroupSFM.Machine.Seed.Bids

open CongruencySubmodular CongruencySubmodular.Offers CongruencySubmodular.Tables

variable {G : Type} [Fintype G] [AddCommGroup G] {d h : ℕ} (e : Fin (Fintype.card G) ≃ G)

theorem askProgram {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {a : ∀ u, Pins (Fin (n u))}
    (ha : SP E (fun u ↦ masks (a u))) : SP E (fun u ↦ askRow (a u)) := by
  refine ha.both (ha.fst.len.vec ?_)
  intro D l hi
  have ht := (ha.snd.pull l).insert (i := fun u : Steps n ↦ u.2) hi
  exact (ha.fst.pull l).both ht

def start : Env (Instance G d) :=
  ⟨fun _ ↦ silent,dim,initial e,fun I B ↦ (raw e I).width ≤ B,sourceWords e,
    Small.budget fun I _ t ↦ (width e I).le.trans t⟩

def prefixValue (I : Instance G d) := (seed false).pair (initial e I)

def front (h : ℕ) (I : Instance G d) :=
  (prefixValue e I).pair (.list askRow (opts I.n h))

theorem before (h : ℕ) : SP (start (d := d) e) (front e h) := by
  have arg : SP (start (d := d) e) (initial e) := Run.arg _
  have hn : SP (start (d := d) e) (fun I ↦ .idx I.n) := arg.snd.snd.len
  have hc := hn.choicesList (Run.const _ h) ((hn.idx_time.add (.const 1)).pow h)
  have hp : SP (start (d := d) e) (fun I ↦ .list masks (opts I.n h)) := hc.product hc
  refine (((Run.one _).both (Run.one _)).both arg).both (Q := fun _ _ ↦ True) ?_
  exact hp.len.vec fun D l hi ↦ askProgram ((hp.pull l).listGet (i := fun i ↦ i.2) hi)

theorem front_width (I : Instance G d) :
    (front e h I).width ≤ (raw e I).width := by
  simp [front,prefixValue,seed,Value.list,Value.width,askRow,qwidth,width]

omit [Fintype G] [AddCommGroup G] in
theorem queriesTime (h : ℕ) : Time (@dim G d) (fun I ↦ q I.n h) := by
  simp only [q,opts,pairs_length,List.length_finRange]
  exact ((Small.base.mono n_le).add (.const 1)).pow _

omit [Fintype G] [AddCommGroup G] in
theorem rowTime : Time (@dim G d) (fun I ↦ rowSize I.n) := by
  have sn : Time (@dim G d) Instance.n := Small.base.mono n_le
  have sr := ((Small.const 2).mul sn).add (.const 5)
  exact (sr.add (((sn.mul sr).add sn).add (.const 1))).add (.const 1)

omit [Fintype G] [AddCommGroup G] in
theorem volumeTime (h : ℕ) : Time (@dim G d) (fun I ↦ volume I.n h) :=
  (((queriesTime h).mul rowTime).add (queriesTime h)).add (.const 1)

omit [Fintype G] [AddCommGroup G] in
theorem costTime (h : ℕ) : Time (@dim G d) (fun I ↦ cost I.n h) := by
  have sn : Time (@dim G d) Instance.n := Small.base.mono n_le
  have r : Time (@dim G d) (fun I ↦ rowCost I.n) :=
    ((Small.const 3).add (((Small.const 3).add (sn.mul (.const 10))).add (.const 2))).add (.const 2)
  have u := ((Small.const 8).add r).add (.const 1)
  exact ((Small.const 1).add (((Small.const 3).add ((queriesTime h).mul
    u)).add (.const 2))).add (.const 2)

abbrev Session (G : Type) (d h : ℕ) := (I : Instance G d) × ReplyVec I.n h

def assembled (v : Session G d h) := (initial e v.1).pair (replies v.2)

def finishEnv : Env (Session G d h) :=
  ⟨fun _ ↦ silent,fun v ↦ dim v.1,assembled e,fun v B ↦ (assembled e v).width ≤ B,
    (((sourceWords e).add (volumeTime h)).add (.const 1) |>.pull Sigma.fst).mono
      fun v ↦ Nat.succ_le_succ (Nat.add_le_add le_rfl (replies_size v.2)),
    Small.budget fun _ _ t ↦ t⟩

variable [DecidableEq G]

def solution (v : Session G d h) :=
  Offers.output e (race e v.1.g v.1.a v.1.r v.1.T (transcript v.2))

set_option maxHeartbeats 800000 in
theorem after : SP (finishEnv (d := d) (h := h) e) (solution e) := by
  have arg : SP (finishEnv (d := d) (h := h) e) (assembled e) := Run.arg _
  have hg : SP (finishEnv (d := d) (h := h) e) (fun _ ↦ .group e) :=
    (Run.const _ (e.symm 0).val).both arg.fst.snd.fst
  have ha : SP (finishEnv (d := d) (h := h) e) (fun v ↦ .element e v.1.a) :=
    arg.fst.fst.fst.fst
  have hr : SP (finishEnv (d := d) (h := h) e) (fun v ↦ .element e v.1.r) :=
    arg.fst.fst.fst.snd
  have hs : SP (finishEnv (d := d) (h := h) e) (fun v ↦ .list receipt (List.ofFn v.2)) :=
    arg.snd.congr fun v ↦ replies_list v.2
  have he := finish (E := finishEnv (d := d) (h := h) e) (G := fun _ ↦ G) (e := fun _ ↦ e)
    (n := fun v ↦ v.1.n) (k := fun v ↦ v.1.k) (d := fun _ ↦ d)
    (g := fun v ↦ v.1.g) (a := fun v ↦ v.1.a) (r := fun v ↦ v.1.r)
    (T := fun v ↦ v.1.T) (xs := fun v ↦ List.ofFn v.2)
    (planList arg.fst.fst.snd.len hg (Fintype.card G)) hg arg.fst.snd.snd ha hr arg.fst.fst.snd hs
  exact he

end GroupOptimization.GroupSFM.Machine.Seed.Bids
