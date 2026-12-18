import GroupOptimization.CongruencySubmodular.Offers.Variable

/-! # Uniform cost bounds for table inputs -/

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Offers.Runtime

open GroupSFM GroupSFM.Machine GroupSFM.Machine.Seed Seed.Bids Tables

structure Task where
  G : Type
  add : AddCommGroup G
  fin : Fintype G
  eq : DecidableEq G
  e : Fin (Fintype.card G) ≃ G
  d : ℕ
  I : Instance G d
  pos : 1 ≤ d

attribute [local instance] Task.add Task.fin Task.eq

namespace Task

def m (u : Task) := Fintype.card u.G
def arity (u : Task) := if u.I.k = 0 then 1 else u.d
def h (u : Task) := Tables.depth u.m u.arity
def base (u : Task) := dim u.I + u.m + u.d + 2
def power (u : Task) := 2 * Tables.depth u.m u.d + 2 * u.m + 1
def scale (u : Task) := u.base ^ u.power

theorem big (u : Task) : u.base ≤ u.scale := Nat.le_self_pow (by simp [power]) _
theorem sizeTime : Time scale (fun u ↦ dim u.I) :=
  Small.base.mono fun u ↦ le_trans (by unfold base; omega) u.big
theorem orderTime : Time scale m :=
  Small.base.mono fun u ↦ le_trans (by unfold base; omega) u.big
theorem arityTime : Time scale d :=
  Small.base.mono fun u ↦ le_trans (by unfold base; omega) u.big
theorem vertices : Time scale (fun u ↦ u.I.n) := sizeTime.mono fun u ↦ n_le u.I

theorem plansTime : Time scale (fun u ↦ (u.m * u.I.k + 1)^u.m) := by
  refine Small.base.mono fun u ↦ ?_
  have w : u.m * u.I.k + 1 ≤ u.base ^ 2 := by
    have k := k_le u.I
    have le := Nat.mul_le_mul (show u.m ≤ u.base by unfold base; omega)
      (show u.I.k ≤ u.base - 1 by unfold base; omega)
    rw [sq]
    have hb : 2 ≤ u.base := by unfold base; omega
    rw [Nat.mul_sub, mul_one] at le
    have : 0 < u.base * u.base := Nat.mul_pos (by omega) (by omega)
    omega
  refine (Nat.pow_le_pow_left w _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by unfold base; omega) (by unfold power; omega)

theorem allowed (u : Task) : u.h ≤ Tables.depth u.m u.d := by
  have le : u.arity ≤ u.d := by unfold arity; split; exact u.pos; exact le_rfl
  unfold h Tables.depth beta nu
  gcongr

theorem pairsTime : Time scale (fun u ↦ q u.I.n u.h) := by
  simp only [q,opts,pairs_length,List.length_finRange]
  refine Small.base.mono fun u ↦ ?_
  have h := n_le u.I
  exact (Nat.pow_le_pow_left (show u.I.n + 1 ≤ u.base by unfold base; omega) _).trans
    (Nat.pow_le_pow_right (by unfold base; omega) (by have := u.allowed; unfold power; omega))

theorem rows : Time scale (fun u ↦ rowSize u.I.n) := by
  have sr := ((Small.const 2).mul vertices).add (.const 5)
  exact (sr.add (((vertices.mul sr).add vertices).add (.const 1))).add (.const 1)

theorem storage : Time scale (fun u ↦ volume u.I.n u.h) :=
  (((pairsTime.mul rows).add pairsTime).add (.const 1))

theorem charge : Time scale (fun u ↦ cost u.I.n u.h) := by
  have r : Time scale (fun u ↦ rowCost u.I.n) :=
    ((Small.const 3).add (((Small.const 3).add (vertices.mul (.const 10))).add (.const 2))).add (.const 2)
  have t := ((Small.const 8).add r).add (.const 1)
  exact ((Small.const 1).add (((Small.const 3).add (pairsTime.mul t)).add (.const 2))).add (.const 2)

def src (u : Task) := initial u.e u.I
def data (u : Task) := raw u.e u.I
def requests (u : Task) := front u.e u.h u.I

theorem words : Time scale (fun u ↦ u.src.words) := by
  have a := orderTime
  have s := sizeTime
  have v := arityTime
  have row : Time scale (fun u ↦ rowBound u.m u.d (dim u.I)) :=
    pairVol (sizeVol v (s.add (.const 1))) (pairVol a (sizeVol s (pairVol a (.const 1))))
  have t : Time scale (fun u ↦ tableBound u.m u.d (dim u.I)) :=
    pairVol (sizeVol v (sizeVol s s)) (sizeVol s row)
  exact (pairVol (pairVol (pairVol a a) (sizeVol s t))
    (pairVol (sizeVol a (sizeVol a a)) (sizeVol s a))).mono fun u ↦
      pw (pw (pw (groupWords u.e _) (groupWords u.e _))
        (vector (k_le u.I) (tableWords u.e u.I)))
        (pw (vector le_rfl fun _ ↦ vector le_rfl fun _ ↦ groupWords u.e _)
          (vector (n_le u.I) fun _ ↦ groupWords u.e _))

def env : Env Task :=
  ⟨fun _ ↦ silent,scale,src,fun u B ↦ u.data.width ≤ B,words,
    Small.budget fun u _ t ↦ (width u.e u.I).le.trans t⟩

theorem height : Seed.SP env (fun u ↦ .idx u.h) := by
  have arg : Seed.SP env src := Seed.Run.arg _
  have hm : Seed.SP env (fun u ↦ .idx u.m) := arg.snd.fst.len
  have table := arg.fst.snd
  have one := Seed.Run.one env
  have two := Seed.Run.const env 2
  have hd : Seed.SP env (fun u ↦ .idx u.arity) := by
    apply (table.len.eq (Seed.Run.zero env)).branch
    · exact (Seed.Run.one _).congr fun u ↦ by simp [arity,u.2]
    · have l := Seed.liftOn env fun u ↦ u.I.k ≠ 0
      refine ((table.pull l).get (i := fun u ↦ ⟨0,Nat.pos_of_ne_zero u.2⟩)
        (Seed.Run.zero _)).fst.len.congr fun u ↦ ?_
      simp [arity,u.2]
  have z := hm.sub one
  have t := (((hd.add one).mul hm).add ((Seed.Run.const env 12).mul z)).add ((two.mul hd).mul hm)
  exact z.mul (hd.add (two.mul t))

theorem build : Seed.SP env requests := by
  have arg : Seed.SP env src := Seed.Run.arg _
  have hn : Seed.SP env (fun u ↦ .idx u.I.n) := arg.snd.snd.len
  have hc := hn.choicesList height (pairsTime.mono fun u ↦ by
    simp only [q,opts,pairs_length,List.length_finRange]
    exact Nat.pow_le_pow_right (by omega) (by omega))
  have hp : Seed.SP env (fun u ↦ .list masks (opts u.I.n u.h)) := hc.product hc
  refine (((Seed.Run.one _).both (Seed.Run.one _)).both arg).both (Q := fun _ _ ↦ True) ?_
  exact hp.len.vec fun D l hi ↦ askProgram ((hp.pull l).listGet (i := fun i ↦ i.2) hi)

abbrev Transcript := (u : Task) × ReplyVec u.I.n u.h
def joint (v : Transcript) := v.1.src.pair (replies v.2)
def finalEnv : Env Transcript :=
  ⟨fun _ ↦ silent,fun v ↦ v.1.scale,joint,fun v B ↦ (joint v).width ≤ B,
    (((words.add storage).add (.const 1)).pull Sigma.fst).mono
      fun v ↦ Nat.succ_le_succ (Nat.add_le_add le_rfl (replies_size v.2)),
    Small.budget fun _ _ t ↦ t⟩

def result (v : Transcript) := solution v.1.e (d := v.1.d) (h := v.1.h) ⟨v.1.I,v.2⟩

set_option maxHeartbeats 1000000 in
theorem choose : Seed.SP finalEnv result := by
  have arg : Seed.SP finalEnv joint := Seed.Run.arg _
  have hg : Seed.SP finalEnv (fun v ↦ .group v.1.e) := readGroup arg.fst.snd.fst
  have hs : Seed.SP finalEnv (fun v ↦ .list receipt (List.ofFn v.2)) :=
    arg.snd.congr fun v ↦ replies_list v.2
  exact finish (E := finalEnv) (G := fun v ↦ v.1.G) (e := fun v ↦ v.1.e)
    (n := fun v ↦ v.1.I.n) (k := fun v ↦ v.1.I.k) (d := fun v ↦ v.1.d)
    (g := fun v ↦ v.1.I.g) (a := fun v ↦ v.1.I.a) (r := fun v ↦ v.1.I.r)
    (T := fun v ↦ v.1.I.T) (xs := fun v ↦ List.ofFn v.2)
    (allPlans arg.fst.fst.snd.len hg (plansTime.pull Sigma.fst))
    hg arg.fst.snd.snd arg.fst.fst.fst.fst arg.fst.fst.fst.snd arg.fst.fst.snd hs

end Task
end GroupOptimization.CongruencySubmodular.Offers.Runtime
