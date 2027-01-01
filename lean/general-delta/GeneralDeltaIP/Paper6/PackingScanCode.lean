import GeneralDeltaIP.Paper6.PackingScan

/-! # Finding a minimal parity conflict in strongly polynomial time -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open private eraseCode from GeneralDeltaIP.ReachCode.Results

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

theorem scanCode {W : Ω → Type} {L : ∀ i, Stable.Numbering (W i)}
    {D : ∀ i, Finset (W i × W i)} {P : ∀ i, Finset (W i × W i) → Prop}
    (edges : SP E (fun i ↦ (L i).edges (D i)))
    (test : ∀ F : Env (Steps (fun i ↦ (L i).n * (L i).n)), Lift F E Sigma.fst →
      ∀ B : ∀ i : Steps (fun i ↦ (L i).n * (L i).n), Finset (W i.1 × W i.1),
        SP F (fun i ↦ (L i.1).edges (B i)) →
        SP F (fun i ↦ .bit (decide (P i.1 (B i))))) :
    SP E (fun i ↦ (L i).edges (scan (L i) (P i) (D i) ((L i).n * (L i).n))) := by
  let state := fun i k ↦ (L i).edges (scan (L i) (P i) (D i) k)
  let count := fun i ↦ (L i).n * (L i).n
  have size : SP E (fun i ↦ .idx (count i)) := edges.len.mul edges.len
  have store : Storage E count state (fun _ _ _ ↦ True) := by
    constructor <;> simp [state, Stable.Numbering.edges, Stable.Numbering.table, Value.words, Value.width]
    · have m := edges.len.idx_time
      exact ((((m.mul ((m.add m).add (.const 1))).add m).add (.const 1)).pull Sigma.fst)
    · exact (GroupSFM.Machine.Small.const 0).mono fun _ ↦
        Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  refine size.fold edges store fun F l idx current ↦ ?_
  let old := fun i : Steps count ↦ scan (L i.1) (P i.1) (D i.1) i.2.val
  have cut := eraseCode (E := F) (L := fun i ↦ L i.1) (D := old) (j := fun i ↦ i.2)
    current idx
  have ok := test F l _ cut
  refine (ok.ite cut current).congr fun i ↦ ?_
  have valid : i.2.val < ((L i.1).prod (L i.1)).n := i.2.isLt
  simp only [state, scan, dite_eq_left valid, old]
  split
  · next h => exact congrArg (L i.1).edges (ite_eq_left h).symm
  · next h => exact congrArg (L i.1).edges (ite_eq_right h).symm

open WalkLP

theorem conflictCode {D : ∀ i, Arcs (Fin (n i))} (size : SP E (fun i ↦ .idx (n i)))
    (edges : SP E (fun i ↦ (states (n i)).edges (D i))) :
    SP E (fun i ↦ .bit (decide (conflict (D i)))) := by
  refine (size.any (R := fun i x ↦ ∃ b, CanReach (D i) (x,b) (x,!b)) ?_).iff fun _ ↦ Iff.rfl
  intro F l x
  have h (b : Bool) := Stable.Numbering.canReachCode (E := F)
    (L := fun i ↦ states (n i.1)) (D := fun i ↦ D i.1)
    (s := fun i ↦ (i.2,b)) (t := fun i ↦ (i.2,!b))
    (edges.pull l) (nodeKey x b) (nodeKey x (!b))
  exact ((h false).disj (h true)).iff fun i ↦ by simp

theorem extractCode {D : ∀ i, Arcs (Fin (n i))} (size : SP E (fun i ↦ .idx (n i)))
    (edges : SP E (fun i ↦ (states (n i)).edges (D i))) :
    SP E (fun i ↦ (states (n i)).edges (extract (vertices (n i)) (D i))) :=
  scanCode (L := fun i ↦ states (n i)) (P := fun _ ↦ conflict) (D := D) edges
    fun F l B h ↦ conflictCode (E := F) (n := fun i ↦ n i.1) (D := B) (size.pull l) h

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
