import GroupOptimization.Minimization.Batch
import GroupOptimization.Minimization.ExchangeProgram
import GroupOptimization.Minimization.CompressProgram

/-!
# Programs constructing the retained and moved slots
-/

namespace GroupOptimization.GroupSFM.Machine

open Schrijver SchrijverSFM
open scoped Classical

universe w

variable {Ω : Type w} {E : Env Ω} {m n : Ω → ℕ} {R : Ω → ℕ → ℕ}
variable {P : ∀ u, State (n u)} {f : ∀ u, ValueFunction (n u)}
variable {p : ∀ u, Triple (n u)} {e : ∀ u, Exchange (n u)}

namespace Run

theorem concat {U : Ω → Type*} {encode : ∀ u, U u → Value}
    {x : ∀ u, Fin (m u) → U u} {y : ∀ u, Fin (n u) → U u}
    (hx : SP E (fun u ↦ .vec (m u) fun i ↦ encode u (x u i)))
    (hy : SP E (fun u ↦ .vec (n u) fun j ↦ encode u (y u j))) :
    SP E (fun u ↦ .vec (m u + n u) fun k ↦ encode u (Fin.append (x u) (y u) k)) := by
  let N := fun u ↦ m u + n u
  refine (hx.len.add hy.len).vec fun D l hk ↦ ?_
  refine (hk.lt (hx.len.pull l)).branchOn ?_ ?_
  · intro F r
    let i := fun u : {u : Steps N // u.2.val < m u.1} ↦ (⟨u.1.2.val, u.2⟩ : Fin (m u.1.1))
    refine ((hx.pull (r.trans l)).get (i := i) (hk.pull r)).congr fun u ↦ ?_
    have h : (i u).castAdd (n u.1.1) = u.1.2 := rfl
    rw [← h, Fin.append_left]
  · intro F r
    let j := fun u : {u : Steps N // ¬ u.2.val < m u.1} ↦
      (⟨u.1.2.val - m u.1.1, by
        have h := u.2
        have t : u.1.2.val < m u.1.1 + n u.1.1 := u.1.2.isLt
        omega⟩ : Fin (n u.1.1))
    have hj := (hk.pull r).sub (hx.len.pull (r.trans l))
    refine ((hy.pull (r.trans l)).get (i := j) hj).congr fun u ↦ ?_
    have h : (j u).natAdd (m u.1.1) = u.1.2 := by
      apply Fin.ext
      exact Nat.add_sub_of_le (not_lt.mp u.2)
    rw [← h, Fin.append_right]

theorem amount (hp : SP E (fun u ↦ .pack (P u))) (ht : SP E (fun u ↦ .triple (p u)))
    (hx : SP E (fun u ↦ .rats (SchrijverSFM.point (f u) (P u).mix)))
    (he : SP E (fun u ↦ .splitMass (e u))) :
    SP E (fun u ↦ .rat ((P u).amount (f u) (p u) (e u))) := by
  have hw := hp.weightAt ht.snd.snd
  refine (he.snd.eqQ (.zeroQ E)).branchOn ?_ ?_
  · intro _ l
    exact (hw.pull l).congr fun u ↦ by rw [Pack.amount, ite_eq_left u.2]
  · intro _ l
    have hd := ((hx.entry ht.snd.fst).negQ.pull l).divQ (he.snd.pull l) fun u ↦ u.2
    exact ((hw.pull l).minQ hd).congr fun u ↦ by rw [Pack.amount, ite_eq_right u.2]

theorem batch {a : Ω → ℚ} (hp : SP E (fun u ↦ .pack (P u)))
    (ht : SP E (fun u ↦ .triple (p u))) (he : SP E (fun u ↦ .splitMass (e u)))
    (hm : SP E (fun u ↦ .vec (n u) fun v ↦ .order ((e u).moved v)))
    (ha : SP E (fun u ↦ .rat (a u))) :
    SP E (fun u ↦ .pack ((P u).batch (p u) (e u) (a u))) := by
  have ho := hp.fst.concat (U := fun u ↦ Order (n u)) (encode := fun _ ↦ Value.order)
    (x := fun u ↦ (P u).ord) (y := fun u ↦ (e u).moved) hm
  have h1 := hp.snd.len.vector (x := fun u j ↦ (P u).wt j - if j = (p u).i then a u else 0)
    fun D l hj ↦ ((hp.pull l).weightAt hj).subQ
      ((hj.eqFin (ht.snd.snd.pull l)).iteQ (ha.pull l) (.zeroQ D))
  have hi := (hp.orderAt ht.snd.snd).intervalMask ht.fst ht.snd.fst
  have h2 := hi.len.vector (x := fun u v ↦
      if v ∈ interval ((P u).ord (p u).i) (p u).s (p u).t then a u * (e u).share v else 0)
    fun D l hv ↦ ((hi.pull l).mem hv).iteQ
      ((ha.pull l).mulQ ((he.fst.pull l).entry hv)) (.zeroQ D)
  exact ho.both (h1.concat (U := fun _ ↦ ℚ) (encode := fun _ ↦ Value.rat) h2)

end Run

theorem Evaluates.raw (ev : Evaluates E f R) (hp : SP E (fun u ↦ .pack (P u)))
    (ht : SP E (fun u ↦ .triple (p u)))
    (ha : SP E (fun u ↦ .mat ((P u).table (f u))))
    (hx : SP E (fun u ↦ .rats (SchrijverSFM.point (f u) (P u).mix)))
    (hf : ∀ u, Submodular (f u))
    (hv : ∀ u, Test (P u) (f u) (p u).s (p u).t (p u).i) :
    SP E (fun u ↦ .pack ((P u).raw (hf u) (p u))) := by
  have ho := hp.orderAt ht.snd.snd
  have hm := (ev.moved ho ht.fst).forget
  have hc := Run.changesTable (ha.line ht.snd.snd) hm
  have hs := ho.splitMass ht.fst ht.snd.fst hc hf (fun u ↦ (hv u).2.2.2.1)
  refine hs.share fun D l he _ ↦ ?_
  have hd := (hp.pull l).amount (ht.pull l) (hx.pull l) he
  refine (hp.pull l).batch (ht.pull l) he ?_ hd
  refine (ho.len.pull l).vec fun F r hi ↦ ?_
  have h := r.trans l
  exact ((ho.pull h).move (ht.fst.pull h) hi).congr fun _ ↦ by rw [exchange_moved]; rfl

end GroupOptimization.GroupSFM.Machine
