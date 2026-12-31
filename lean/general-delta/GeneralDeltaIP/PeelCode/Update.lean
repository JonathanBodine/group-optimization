import GeneralDeltaIP.PeelCode.Minimum

/-! # Subtracting a single path from the residual matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Peel

open Finset GroupSFM.Machine
open scoped Classical

def encode {m : ℕ} (p : ℤ × (Node (Fin m) → Node (Fin m) → ℤ)) : Value :=
  Value.pair (.rat p.1) ((Numbering.fin m).node.loads p.2)

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {z : ∀ i, Fin (n i)}
    {k : Ω → ℤ} {f : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → ℤ}

theorem nextCode (first : SP E (fun i ↦ .idx (z i).val))
    (start : SP E (fun i ↦ Value.pair (.rat (k i)) ((Numbering.fin (n i)).node.loads (f i)))) :
    SP E (fun i ↦ encode (next (Numbering.fin (n i)) (z i) (k i) (f i))) := by
  let L := fun i ↦ Numbering.fin (n i)
  let D := fun i ↦ path (L i) (z i) (f i)
  have edges := pathCode first start.snd
  have delta := amountCode z start.snd edges start.fst
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact (start.fst.subQ delta).congr fun _ ↦ by simp [next]
  · unfold Numbering.loads Value.integerMatrix Value.integerVector Value.rats
    refine edges.len.vec fun _ l u ↦ (edges.len.pull l).vec fun _ r v ↦ ?_
    have entry := ((start.snd.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)).get
      (i := fun i ↦ i.2) v
    have edge := ((edges.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)).get
      (i := fun i ↦ i.2) v
    refine (edge.holds.ite (entry.subQ (delta.pull (r.trans l))) entry).congr fun i ↦ ?_
    by_cases h : ((L i.1.1).node.e i.1.2, (L i.1.1).node.e i.2) ∈ D i.1.1
    all_goals unfold D L at h
    all_goals simp [next, pulse, h]

end GroupOptimization.GeneralDeltaIP.Stable.Peel
