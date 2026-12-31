import GeneralDeltaChallenges.FlowSearch
import GeneralDeltaIP.FlowPiece.Center
import GroupOptimization.Minimization.Masks

/-! # Forming the chain by comparing frontier masks, table keys, and marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP TrimodularIP.Margin Certificates

namespace Search

variable {G : Type} [AddCommGroup G] {g : ℕ} {Ω : Type} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {m : Ω → ℕ}
  {w : ∀ i, Fin (m i) → (J i).Offer} {d : ∀ i, (J i).Word}

omit [AddCommGroup G] in
private theorem nodeEq {x y : ∀ i, (J i).Node}
    (a : SP F (fun i ↦ (J i).nodeData e (x i)))
    (b : SP F (fun i ↦ (J i).nodeData e (y i))) :
    SP F (fun i ↦ .bit (decide (x i = y i))) := by
  have sets : SP F (fun i ↦ .bit (decide ((x i).1 = (y i).1))) := by
    refine (a.fst.len.all (R := fun i k ↦ (Atlas.number (J i).n).e k ∈ (x i).1 ↔
      (Atlas.number (J i).n).e k ∈ (y i).1) ?_).iff ?_
    · intro _ l j
      have p := Atlas.Code.readBit (a.fst.pull l) j
      have q := Atlas.Code.readBit (b.fst.pull l) j
      exact ((p.imp q).conj (q.imp p)).iff fun _ ↦ iff_iff_implies_and_implies.symm
    intro i
    constructor
    · intro eq
      ext v
      obtain ⟨k,rfl⟩ := (Atlas.number (J i).n).e.surjective v
      exact eq k
    intro eq k
    rw [eq]
  have word : SP F (fun i ↦ .bit (decide ((x i).2.1 = (y i).2.1))) := by
    refine (a.snd.fst.len.all (R := fun i k ↦ (x i).2.1 k = (y i).2.1 k) ?_).iff
      fun _ ↦ funext_iff.symm
    intro _ l j
    exact ((a.snd.fst.pull l).get (i := fun i ↦ i.2) j).eqFin
      ((b.snd.fst.pull l).get (i := fun i ↦ i.2) j)
  have mark := (a.snd.snd.eq b.snd.snd).iff (B := fun i ↦ (x i).2.2 = (y i).2.2)
    fun _ ↦ Fin.ext_iff.symm.trans e.symm.injective.eq_iff
  exact (sets.conj (word.conj mark)).iff fun _ ↦ by simp only [Prod.ext_iff]

private theorem source {m : ℕ} {V : Type} (D : Chain m V) (j : Fin m) :
    D.src j = D.first ↔ j ∈ univ.filter fun i ↦ D.src i = D.first := by simp

private theorem dest {m : ℕ} {V : Type} (D : Chain m V) (j : Fin m) :
    D.dst j = D.last ↔ j ∈ univ.filter fun i ↦ D.dst i = D.last := by simp

private theorem matchEdge {m : ℕ} {V : Type} (D : Chain m V) (j k : Fin m) :
    D.dst j = D.src k ↔ k ∈ univ.filter fun i ↦ D.dst j = D.src i := by simp

theorem chainInput
    (s : SP F (fun i ↦ (J i).nodeData e (J i).startNode))
    (t : SP F (fun i ↦ (J i).nodeData e ((J i).stopNode (d i))))
    (a : SP F (fun i ↦ .vec (m i) fun j ↦ (w i j).data e)) :
    SP F (fun i ↦ (board (w i) (d i)).input) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine a.len.mask fun _ l j ↦ ?_
    exact ((a.pull l).get (i := fun i ↦ i.2) j).fst.iff fun _ ↦
      ⟨fun h ↦ Finset.mem_filter.mpr ⟨mem_univ _,h⟩,fun h ↦ (Finset.mem_filter.mp h).2⟩
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine a.len.vector fun _ l j ↦ ?_
    exact ((a.pull l).get (i := fun i ↦ i.2) j).snd.snd.snd.fst
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact (nodeEq s t).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine a.len.mask fun _ l j ↦ ?_
    have row := (a.pull l).get (i := fun i ↦ i.2) j
    exact (nodeEq row.snd.fst (s.pull l)).iff fun i ↦
      source (board (w i.1) (d i.1)) i.2
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine a.len.mask fun _ l j ↦ ?_
    have row := (a.pull l).get (i := fun i ↦ i.2) j
    exact (nodeEq row.snd.snd.fst (t.pull l)).iff fun i ↦
      dest (board (w i.1) (d i.1)) i.2
  refine a.len.vec fun _ l j ↦ (a.len.pull l).mask fun _ u k ↦ ?_
  have prev := (a.pull l).get (i := fun i ↦ i.2) j
  have next := (a.pull (u.trans l)).get (i := fun i ↦ i.2) k
  exact (nodeEq (prev.snd.snd.fst.pull u) next.snd.fst).iff fun i ↦
    matchEdge (board (w i.1.1) (d i.1.1)) i.1.2 i.2

end Search

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
