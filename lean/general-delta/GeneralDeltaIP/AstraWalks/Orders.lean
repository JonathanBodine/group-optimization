import GeneralDeltaChallenges.AstraWalksOrders
import GeneralDeltaIP.Paper6.OrderSolve
import GeneralDeltaIP.Paper6.Short
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictStart

/-! # A single program for the diagram and its gain certificates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Flow.Orders GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders Certificates TrimodularIP.Program NetworkOpt
open scoped Classical
open private closed_zero from GeneralDeltaIP.Paper6.Short

theorem centerPotential : CenterPotential := by
  intro n e G _ D w Q c φ hw bound routes j ht hh hj
  obtain ⟨p,_,ps,pf,_,_,la,_,pg⟩ := routes _ ht
  obtain ⟨r,q,rs,rf,qs,qf,lb,lq,rg⟩ := routes _ hh
  have pa : Follows D c p.arcs (D.tail j) := ps ▸ pf ▸ p.follows
  have pb : Follows D c r.arcs (D.head j) := rs ▸ rf ▸ r.follows
  have qb : Follows D (D.head j) q.arcs c := qs ▸ qf ▸ q.follows
  rw [← pg,← rg]
  unfold Walk.gain
  have first := closed_zero hw bound (L := p.arcs ++ j :: q.arcs)
    ((follows_append ..).mpr ⟨_,pa,⟨rfl,qb⟩⟩) (by
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      linarith)
  have second := closed_zero hw bound (L := r.arcs ++ q.arcs)
    ((follows_append ..).mpr ⟨_,pb,qb⟩) (by
      simp only [List.map_append,List.sum_append]
      linarith)
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at first second
  exact eq_sub_iff_add_eq.mpr (add_right_cancel
    (show _ + ((q.arcs).map D.gain).sum = _ from by rw [second,add_comm (D.gain j),add_assoc,first]))

namespace Schedule

theorem words : Time size (fun i ↦ i.src.words) := by
  have t : Time size size := Small.base
  refine ((((t.mul t).mul t).mul (.const 10)).add ((t.mul t).mul (.const 10)) |>.add
    (t.mul (.const 20)) |>.add (.const 30)).mono fun i ↦ ?_
  have le (f : Fin i.e → Fin i.n) : ∑ j, (f j).val ≤ i.e * i.n := by
    simpa using sum_le_sum (s := univ) (fun j _ ↦ (f j).isLt.le)
  have m := labelWords i.L
  simp only [src,Value.words,Value.rats_words,size,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul]
  have h : i.L.m ≤ i.n + i.e + i.L.m := by omega
  have b : i.L.m * i.L.m * i.L.m ≤
      (i.n + i.e + i.L.m) * (i.n + i.e + i.L.m) * (i.n + i.e + i.L.m) := by gcongr
  nlinarith [le i.u,le i.v]

def plan (C : ℕ) (i : Schedule) :=
  Flow.Orders.make (Flow.Tolls.network i.u i.v i.L) i.w i.h (formulas C)

theorem correct {C : ℕ} (pos : 1 ≤ C) (i : Schedule) :
    i.reply C ((plan C i).input i.L.e) := by
  let D := Flow.Tolls.network i.u i.v i.L
  refine ⟨plan C i,rfl,make_covers D i.w i.h _ _ _ ?_,?_⟩
  · intro T time
    apply cover _ pos
    rw [Nat.cast_add] at time
    linarith
  intro A B edge
  obtain ⟨c,near⟩ := edge.2.2.2
  have routes : ∀ x ∈ A \ B, Routes D i.w c x ((plan C i).tag c) :=
    fun _ hx ↦ make_routed D i.w i.h (formulas C) c _ (near hx)
  exact ⟨edge.2.2.1,c,near,routes,fun bound j ht hh hj ↦
    centerPotential D i.w _ c _ i.h bound routes j ht hh (by linarith)⟩

end Schedule

theorem labelledDiagrams : LabelledDiagrams := by
  intro C pos
  -- The encoding routines use a small index type. Index by the graph of the
  -- input and output relation, so choosing representatives loses no possible output.
  let vals (i : Schedule) := (i.size,i.src,(Schedule.plan C i).input i.L.e)
  let Ω := Set.range vals
  let r (x : Ω) := x.property.choose
  have eq (x : Ω) : vals (r x) = x.val := x.property.choose_spec
  let N (x : Ω) := (r x).size
  let src (x : Ω) := (r x).src
  have words : Time N (fun i ↦ (src i).words) := Schedule.words.pull r
  let E := Certificates.make N src words
  have arg : Act E src := Act.arg _ rfl
  have out := mapAct arg.fst arg fun _ a ↦
    encode (tail := fun i ↦ (r i).u) (head := fun i ↦ (r i).v) (L := fun i ↦ (r i).L)
      (w := fun i ↦ (r i).w) (formulas C) (fun i ↦ (r i).h) a.snd.fst a.snd.snd.fst
      a.snd.snd.snd.fst a.snd.snd.snd.snd.fst a.snd.snd.snd.snd.snd
  obtain ⟨q,a,b,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun x y ↦ ∀ i, vals i = x.val → i.reply C y) out
    (by
      intro x i hi
      have h := congrArg (fun y ↦ y.2.2) ((eq x).trans hi.symm)
      change i.reply C (vals (r x)).2.2
      rw [h]
      exact Schedule.correct pos i)
  refine ⟨q,a,b,fun i ↦ ?_⟩
  let x : Ω := ⟨vals i,i,rfl⟩
  have hn : N x = i.size := congrArg Prod.fst (eq x)
  have hs : src x = i.src := congrArg (fun y ↦ y.2.1) (eq x)
  have h := run x
  rw [hn,hs] at h
  obtain ⟨t,y,run,calls,time,bits,hy⟩ := h
  exact ⟨t,y,run,calls,time,bits,hy i rfl⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks
