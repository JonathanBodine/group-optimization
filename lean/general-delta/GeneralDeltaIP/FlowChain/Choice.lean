import GeneralDeltaIP.FlowChain.Scan

/-! # Evaluating and minimizing suffix prices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

namespace Chain

open GroupConstrainedIP TrimodularIP.Margin Certificates

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {m k : Ω → ℕ}
  {V : Ω → Type} {D : ∀ i, Chain (m i) (V i)} {x y : ∀ i, Bid (m i)}

theorem costCode (d : SP E (fun i ↦ (D i).input))
    (a : SP E (fun i ↦ (x i).data)) :
    SP E (fun i ↦ .rat (((x i).word.map (D i).price).sum : ℤ)) := by
  have arr : SP E (fun i ↦ .rats fun j ↦
      ((D i).price ((x i).word.get j) : ℚ)) := by
    refine a.snd.len.vector fun _ l k ↦ ?_
    have edge := (a.snd.pull l).get (i := fun i ↦ i.2) k
    exact (d.snd.fst.pull l).entry (j := fun i : Steps (fun i ↦ (x i).word.length) ↦ (x i.1).word.get i.2) edge
  refine arr.sumQArray.congr fun i ↦ ?_
  rw [← Fin.sum_ofFn]
  change Value.rat (List.ofFn ((Int.cast : ℤ → ℚ) ∘ ((D i).price ∘ (x i).word.get))).sum = _
  rw [← List.map_ofFn,← List.map_ofFn,List.ofFn_get,Int.cast_list_sum]

theorem winsCode (d : SP E (fun i ↦ (D i).input))
    (a : SP E (fun i ↦ (x i).data)) (b : SP E (fun i ↦ (y i).data)) :
    SP E (fun i ↦ .bit (decide ((D i).wins (x i) (y i)))) := by
  have le := (costCode d a).leQ (costCode d b)
  exact (b.fst.imp (a.fst.conj le)).iff fun _ ↦ by simp only [wins,Int.cast_le]

theorem selectCode {f : ∀ i, Fin (m i+1) → Bid (m i)}
    (d : SP E (fun i ↦ (D i).input))
    (b : SP E (fun i ↦ .vec (m i+1) fun j ↦ (f i j).data)) :
    SP E (fun i ↦ (f i (Machine.pick ((D i).winner (f i)))).data) := by
  have j := b.len.selectIndex (R := fun i j ↦ ∀ k, (D i).wins (f i j) (f i k))
    (fun i ↦ (D i).winner (f i)) ?_
  · exact b.get j
  intro _ l j
  have a := (b.pull l).get (i := fun i ↦ i.2) j
  refine (b.len.pull l).all (R := fun i k ↦ (D i.1).wins (f i.1 i.2) (f i.1 k))
    fun _ r k ↦ ?_
  exact winsCode (d.pull (r.trans l)) (a.pull r)
    ((b.pull (r.trans l)).get (i := fun i ↦ i.2) k)

def state {m : ℕ} {V : Type} (D : Chain m V) (k : ℕ) :=
  Value.vec m fun i ↦ (D.scan k (D.dst i)).data

theorem nilCode {q : Ω → Prop} (h : SP E (fun i ↦ .bit (decide (q i)))) :
    SP E (fun i ↦ output (m := m i) (q i) []) :=
  h.both (Run.fixedVector fun j : Fin 0 ↦ Fin.elim0 j)

theorem stepCode {v : ∀ i, V i}
    (d : SP E (fun i ↦ (D i).input))
    (done : SP E (fun i ↦ .bit (decide (v i = (D i).last))))
    (source : SP E (fun i ↦ .vec (m i) fun j ↦ .bit (decide ((D i).src j = v i))))
    (u : SP E (fun i ↦ state (D i) (k i))) :
    SP E (fun i ↦ ((D i).scan (k i+1) (v i)).data) := by
  let f := fun i ↦ (D i).choices ((D i).scan (k i)) (v i)
  have rest : SP E (fun i ↦ .vec (m i) fun j ↦ (f i j.succ).data) := by
    refine u.len.vec fun _ l j ↦ ?_
    have old := (u.pull l).get (i := fun i ↦ i.2) j
    have ok := ((d.fst.pull l).mem j).iff (B := fun i ↦ (D i.1).ok i.2)
      fun i ↦ by simp
    have same := (source.pull l).get (i := fun i ↦ i.2) j
    refine ((ok.conj (same.conj old.fst)).both (old.snd.prepend j)).congr fun i ↦ ?_
    simp only [f,choices,Fin.cons_succ,Bid.data,output]
    congr 2
    funext t
    cases t using Fin.cases <;> rfl
  refine selectCode (f := f) d ?_
  refine (rest.prepend (nilCode (m := m) done)).congr fun i ↦ congrArg (Value.vec _) ?_
  funext t
  cases t using Fin.cases <;> rfl

end Chain
end GroupOptimization.GeneralDeltaIP.Flow.Tables
