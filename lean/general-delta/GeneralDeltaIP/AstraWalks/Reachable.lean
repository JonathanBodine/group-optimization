import GeneralDeltaIP.AstraWalks.Optimal
import GeneralDeltaIP.WalkCode.Matrix
import GeneralDeltaIP.ReachCode.VisitCode

/-! # Dense reachability, ordering the components by their first keys -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


namespace Code

set_option maxHeartbeats 350000

open GroupSFM GroupSFM.Machine Stable

variable {Ω : Type} {E : Env Ω} {J : Ω → Job}

def encode {W : Type} (L : Numbering W) (R : W → W → Prop) :=
  L.table fun x ↦ L.table fun y ↦ Value.bit (decide (R x y))

def serial {W : Type} (L : Numbering W) (x : W) := (L.e.symm x).val

variable {W : Ω → Type} [∀ i, Fintype (W i)] {L : ∀ i, Stable.Numbering (W i)}
    {R : ∀ i, W i → W i → Prop} {u v : ∀ i, W i}

theorem reach (d : SP E (fun i ↦ encode (L i) (R i)))
    (a : SP E (fun i ↦ (L i).key (u i))) (b : SP E (fun i ↦ (L i).key (v i))) :
    SP E (fun i ↦ .bit (decide (ReflTransGen (R i) (u i) (v i)))) := by
  let D i := univ.filter fun x : W i × W i ↦ R i x.1 x.2
  have h : SP E (fun i ↦ (L i).edges (D i)) := d.congr fun i ↦ by
    simp [D,encode,Numbering.edges,Numbering.table]
  exact (Numbering.canReachCode h a b).iff fun _ ↦ by simp [CanReach,D]

theorem cmp (d : SP E (fun i ↦ encode (L i) (R i)))
    (a : SP E (fun i ↦ (L i).key (u i))) (b : SP E (fun i ↦ (L i).key (v i))) :
    SP E (fun i ↦ .bit (decide (root (R i) (serial (L i)) (u i) <
      root (R i) (serial (L i)) (v i)))) := by
  refine (d.len.any (R := fun i j ↦ ReflTransGen (R i) (u i) ((L i).e j) ∧
    ∀ k : Fin (L i).n, ReflTransGen (R i) (v i) ((L i).e k) → j.val < k.val) ?_).iff fun i ↦ ?_
  · intro D l j
    have g := reach (d.pull l) (a.pull l) (WalkLP.atKey (E := D) (fun i ↦ L i.1) j)
    refine g.conj (Q := fun _ _ ↦ True) ((d.len.pull l).all ?_)
    intro H r k
    exact (reach (d.pull (r.trans l)) (b.pull (r.trans l))
      (WalkLP.atKey (E := H) (fun i ↦ L i.1.1) k)).imp ((j.pull r).lt k)
  rw [root_lt]
  constructor
  · rintro ⟨j,m,p⟩
    refine ⟨_,m,fun y h ↦ ?_⟩
    obtain ⟨k,rfl⟩ := (L i).e.surjective y
    simpa [serial] using p k h
  rintro ⟨x,m,p⟩
  obtain ⟨j,rfl⟩ := (L i).e.surjective x
  refine ⟨j,m,fun k h ↦ ?_⟩
  simpa [serial] using p _ h

theorem equiv {A B : Ω → Prop} [DecidablePred A] [DecidablePred B]
    (a : SP E (fun i ↦ .bit (decide (A i)))) (b : SP E (fun i ↦ .bit (decide (B i)))) :
    SP E (fun i ↦ .bit (decide (A i ↔ B i))) :=
  ((a.imp b).conj (b.imp a)).iff fun _ ↦ iff_iff_implies_and_implies.symm

variable {x y : ∀ i, Fin (J i).n} {e : ∀ i, Fin (J i).m}
    {C : ∀ i, Finset (Fin (J i).m)}

theorem endTest (d : SP E (fun i ↦ (J i).data))
    (p : SP E (fun i ↦ .idx (e i).val)) (a : SP E (fun i ↦ .idx (x i).val))
    (b : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (ends ((J i).graph (e i)) (x i) (y i)))) := by
  have t := d.snd.get (i := e) p
  exact (((a.eqFin t.fst.fst).conj (b.eqFin t.snd.fst)).disj
    ((b.eqFin t.fst.fst).conj (a.eqFin t.snd.fst))).iff fun _ ↦ Iff.rfl

theorem physical (d : SP E (fun i ↦ (J i).data)) :
    SP E (fun i ↦ encode (.fin (J i).n) (Adj (J i).graph)) := by
  refine d.fst.vec fun _ l j ↦ (d.fst.pull l).vec fun _ r k ↦ ?_
  exact ((d.snd.len.pull (r.trans l)).any (R := fun i e ↦
    ends ((J i.1.1).graph e) i.1.2 i.2) fun _ t p ↦
      endTest (d.pull (t.trans (r.trans l))) p (j.pull (t.trans r)) (k.pull t)).iff fun _ ↦ Iff.rfl

theorem double (d : SP E (fun i ↦ (J i).data))
    (c : SP E (fun i ↦ .mask (C i))) :
    SP E (fun i ↦ encode (WalkLP.states (J i).n) (Step (J i).graph (C i))) := by
  have n := WalkLP.statesCount d.fst
  refine n.vec fun _ l j ↦ (n.pull l).vec fun D r k ↦ ?_
  obtain ⟨x,a⟩ := WalkLP.nodeParts (d.fst.pull l)
    (WalkLP.atKey (fun i : Steps (fun x ↦ (WalkLP.states (J x).n).n) ↦ WalkLP.states (J i.1).n) j)
  obtain ⟨y,b⟩ := WalkLP.nodeParts (d.fst.pull (r.trans l))
    (WalkLP.atKey (fun i : Steps (fun x : Steps (fun z ↦ (WalkLP.states (J z).n).n) ↦ (WalkLP.states (J x.1).n).n) ↦ WalkLP.states (J i.1.1).n) k)
  have bit := ((a.pull r).eqFin b).neg
  let Z i := (WalkLP.states (J i).n).e
  refine ((d.snd.len.pull (r.trans l)).any (E := D) (n := fun i ↦ (J i.1.1).m) (R := fun i e ↦
    ends ((J i.1.1).graph e) (Z i.1.1 i.1.2).1 (Z i.1.1 i.2).1 ∧
      ((Z i.1.1 i.1.2).2 ≠ (Z i.1.1 i.2).2 ↔ e ∈ C i.1.1)) ?_).iff fun _ ↦ Iff.rfl
  intro H t p
  exact (endTest (d.pull (t.trans (r.trans l))) p (x.pull (t.trans r)) (y.pull t)).conj
    ((equiv (bit.pull t) ((c.pull (t.trans (r.trans l))).mem p)).iff fun i ↦
      iff_congr (not_congr Numbering.binary.e.symm.injective.eq_iff) Iff.rfl)

theorem unpack (d : SP E (fun i ↦ (J i).data))
    (a : SP E (fun i ↦ .idx (x i).val)) (c : SP E (fun i ↦ .mask (C i))) :
    SP E (fun i ↦ .mask (decode (J i).graph (x i) (C i))) := by
  refine d.fst.mask fun D l j ↦ ?_
  have left := cmp (E := D) (u := fun i ↦ i.2) (v := fun i ↦ x i.1) ((physical d).pull l) j (a.pull l)
  have right := reach ((double d c).pull l) (WalkLP.nodeKey (a.pull l) true)
    (WalkLP.nodeKey j true)
  exact (left.disj right).iff fun _ ↦ by rw [decode,mem_filter,and_iff_right (mem_univ _)]; rfl

theorem optionsCode {w : Ω → ℕ} (d : SP E (fun i ↦ (J i).data))
    (p : SP E (fun i ↦ .idx (w i))) (h : Time E.N (fun i ↦ ((J i).m+1)^w i)) :
    SP E (fun i ↦ .list Value.mask (options (J i).graph (w i))) := by
  have first := d.fst.empty.singleton (e := fun _ ↦ Value.mask)
    (a := fun i ↦ (∅ : Finset (Fin (J i).n)))
  have ps := d.fst.finRange.product (d.snd.len.choicesList p h)
  have rest := ps.listMap (B := fun i ↦ Finset (Fin (J i).n))
    (d := fun _ ↦ Value.mask) (f := fun i t ↦ decode (J i).graph t.1 t.2)
    (fun D l a ↦ unpack (E := D) (J := fun i ↦ J i.1) (d.pull l) a.fst a.snd)
  exact first.append rest

end Code
end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

