import GeneralDeltaIP.AstraWalks.Residual
import GeneralDeltaIP.AstraWalks.Tests
import GeneralDeltaIP.AstraWalks.OrderCode

/-! # Computing marked cuts, vertices and edges -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


namespace Code

open GroupSFM GroupSFM.Machine Stable

variable {Ω : Type} {E : Env Ω} {J : Ω → Job}

variable {n k : Ω → ℕ} {r : ∀ i, Fin (n i) → ℕ}
    {B : ∀ i, Finset (Fin (n i))} {v : ∀ i, Fin (n i)}

theorem bandCode (o : SP E (fun i ↦ rankCode (r i))) (m : SP E (fun i ↦ .mask (B i)))
    (p : SP E (fun i ↦ .idx (k i))) (x : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (band (r i) (B i) (k i) (v i)))) := by
  have y := o.get (i := v) x
  have t := m.len.all (R := fun i j ↦ j ∈ B i → j.val < r i (v i)) fun _ l j ↦
    ((m.pull l).mem j).imp (j.lt (y.pull l))
  exact ((y.le p).conj t).iff fun _ ↦ Iff.rfl

variable {r : ∀ i, Fin (J i).n → ℕ} {B : ∀ i, Finset (Fin (J i).n)}

theorem windowCode (d : SP E (fun i ↦ (J i).data)) (o : SP E (fun i ↦ rankCode (r i)))
    (m : SP E (fun i ↦ .mask (B i))) (p : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .mask (window (J i).graph (r i) (B i) (k i))) := by
  refine d.snd.len.mask fun D l j ↦ ?_
  have e := (d.snd.pull l).get (i := fun i ↦ i.2) j
  exact ((bandCode (o.pull l) (m.pull l) (p.pull l) e.fst.fst).conj
    (bandCode (o.pull l) (m.pull l) (p.pull l) e.snd.fst)).iff fun _ ↦ by simp [window]

theorem flags (d : SP E (fun i ↦ (J i).data)) (o : SP E (fun i ↦ rankCode (r i))) :
    SP E (fun i ↦ .mask (marks (J i).graph (r i) (J i).n)) := by
  let B i t := Value.mask (marks (J i).graph (r i) t)
  refine d.fst.fold (s := B) d.fst.empty (Storage.masks d.fst.idx_time) fun D l j a ↦ ?_
  unfold B at a ⊢
  have test := goodCode (d.pull l) (windowCode (d.pull l) (o.pull l) a j)
  refine (d.fst.pull l).mask fun H u x ↦ ?_
  exact (((a.pull u).mem x).disj ((x.eq (j.pull u)).conj (test.pull u).neg)).iff
    fun _ ↦ by simp [marks,push]

theorem incidence_iff {v : V} {T : Finset I} :
    v ∈ vertices f T ↔ ∃ i ∈ T, v = (f i).tail.1 ∨ v = (f i).head.1 := by simp [vertices]

theorem inZone {x y : ∀ i, Fin (J i).n} (d : SP E (fun i ↦ (J i).data))
    (o : SP E (fun i ↦ rankCode (r i))) (v : SP E (fun i ↦ .idx (x i).val))
    (u : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (x i ∈ zone (J i).graph (r i) (y i)))) := by
  have p := u.add (Run.const E 1)
  have a := d.snd.len.any (R := fun i j ↦ crosses (r i) ((y i).val+1) ((J i).graph j) ∧
    (x i = ((J i).graph j).tail.1 ∨ x i = ((J i).graph j).head.1)) (by
      intro H l j
      have e := (d.snd.pull l).get (i := fun i ↦ i.2) j
      have b := ((o.pull l).get e.fst.fst).lt (p.pull l)
      have c := ((o.pull l).get e.snd.fst).lt (p.pull l)
      exact ((equiv b c).neg.conj (((v.pull l).eqFin e.fst.fst).disj
        ((v.pull l).eqFin e.snd.fst))).iff fun _ ↦ Iff.rfl)
  exact (((o.get v).eq u).disj a).iff fun _ ↦ by
    simp only [zone,mem_union,mem_filter,mem_univ,true_and,incidence_iff,inCut]

theorem removeCode (d : SP E (fun i ↦ (J i).data)) (o : SP E (fun i ↦ rankCode (r i))) :
    SP E (fun i ↦ .mask (removed (J i).graph (r i))) := by
  have a := flags d o
  refine d.fst.mask fun D l x ↦ ?_
  refine ((a.len.pull l).any (E := D) (n := fun i ↦ (J i.1).n) (R := fun i y ↦ y ∈ marks (J i.1).graph (r i.1) (J i.1).n ∧
    i.2 ∈ zone (J i.1).graph (r i.1) y) ?_).iff fun _ ↦ by simp [removed]
  intro H t y
  exact ((a.pull (t.trans l)).mem y).conj (inZone (d.pull (t.trans l)) (o.pull (t.trans l))
    (x.pull t) y)

theorem dropCode (d : SP E (fun i ↦ (J i).data)) (b : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ .mask (dropEdges (J i).graph (B i))) := by
  refine d.snd.len.mask fun D l j ↦ ?_
  have e := (d.snd.pull l).get (i := fun i ↦ i.2) j
  exact (((b.pull l).mem e.fst.fst).disj ((b.pull l).mem e.snd.fst)).iff fun _ ↦ dropped.symm

def clear (J : Job) := removed J.graph (order J)
def safe (J : Job) := univ \ dropEdges J.graph (clear J)
def changes (J : Job) := switch J.graph (safe J)

theorem assemble (d : SP E (fun i ↦ (J i).data))
    (h : Time E.N (fun i ↦ ((J i).m+1)^opt (J i))) :
    SP E (fun i ↦ (J i).encodeEdits (order (J i)) (clear (J i)) (changes (J i))) := by
  have o := ranks d h
  have a := removeCode d o
  have b := dropCode d a
  have c : SP E (fun i ↦ .mask (safe (J i))) :=
    b.len.mask fun _ l j ↦ ((b.pull l).mem j).neg.iff fun _ ↦ by simp [safe,clear]
  exact o.both (a.both (b.both (switchCode d c)))

end Code
end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

