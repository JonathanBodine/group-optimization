import GeneralDeltaIP.AstraWalks.Observations
import GeneralDeltaIP.FlowOrder.Enumerate

/-! # A fixed-complexity compiler for Boolean combinations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

namespace Build

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {L : ∀ i, List (Mask (n i))}
    {R : ∀ i, Mask (n i)} {x y : ∀ i, Fin (n i)}

def table {n : ℕ} (L : List (Mask n)) := Value.list Value.mask L

theorem tupleCode (k : ℕ) (d : SP E (fun i ↦ table (L i))) :
    SP E (fun i ↦ .list table (tuples (L i) k)) := by
  unfold table at d
  induction k with
  | zero =>
    exact (Run.nil E (A := fun i ↦ Mask (n i)) (fun _ ↦ Value.mask)).singleton
      (a := fun i ↦ ([] : List (Mask (n i)))) (e := fun _ ↦ table)
  | succ k ih =>
    have a := d.product ih
    have b := a.listMap (B := fun i ↦ List (Mask (n i))) (d := fun _ ↦ table)
      (f := fun _ x ↦ x.1 :: x.2) (fun D _ p ↦ by
        exact (p.fst.singleton (E := D) (e := fun _ ↦ Value.mask)
          (a := fun i ↦ (((L i.1).product (tuples (L i.1) k)).get i.2).1)).append p.snd)
    exact ih.append b

theorem sameCode (d : SP E (fun i ↦ table (L i))) (a : SP E (fun i ↦ .idx (x i).val))
    (b : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (same (L i) (x i) (y i)))) := by
  unfold table at d
  refine (d.len.all (R := fun i j ↦ x i ∈ (L i).get j ↔ y i ∈ (L i).get j) ?_).iff
    fun _ ↦ Iff.rfl
  intro D l j
  have s := (d.pull l).listGet (i := fun i ↦ i.2) j
  have p := s.mem (a.pull l)
  have q := s.mem (b.pull l)
  exact ((p.imp q).conj (q.imp p)).iff fun _ ↦ iff_iff_implies_and_implies.symm

theorem collectCode (d : SP E (fun i ↦ table (L i))) (b : SP E (fun i ↦ .mask (R i))) :
    SP E (fun i ↦ .mask (collect (L i) (R i))) := by
  refine b.len.mask fun D l x ↦ ?_
  refine ((b.len.pull l).any (E := D) (n := fun i ↦ n i.1) (R := fun i y ↦
    y ∈ R i.1 ∧ same (L i.1) i.2 y) ?_).iff fun _ ↦ by simp [collect]
  intro H t y
  exact ((b.pull (t.trans l)).mem y).conj (sameCode (d.pull (t.trans l)) (x.pull t) y)

theorem stagesCode (k : ℕ) (p : SP E (fun i ↦ .idx (n i))) (d : SP E (fun i ↦ table (L i))) :
    SP E (fun i ↦ table (stages (L i) k)) := by
  have t := p.choicesList (Run.const E (2^k)) ((p.idx_time.add (.const 1)).pow (2^k))
  have l := (tupleCode k d).product t
  exact l.listMap (B := fun i ↦ Mask (n i)) (d := fun _ ↦ Value.mask)
    (f := fun _ x ↦ collect x.1 x.2) fun _ _ q ↦ collectCode q.fst q.snd

end Build
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
