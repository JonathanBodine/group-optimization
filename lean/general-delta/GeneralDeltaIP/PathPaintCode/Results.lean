import GeneralDeltaChallenges.PathOptionsCode
import GeneralDeltaIP.PathCells.Results
import GeneralDeltaIP.PathBlockCode.Results
import GeneralDeltaIP.BinaryAdvance.Basic

/-! # Computing the assembled binary path matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

theorem cellsCode : CellsCode := by
  intro Ω E r n k p D P arg
  have masks := blockCode arg
  refine masks.len.vec fun _ l i ↦ ?_
  have current := (masks.pull l).get (i := fun i ↦ i.2) i
  have least := current.len.all (R := fun (u : Steps r) j ↦
    j ∈ block (D u.1) (P u.1) u.2 → u.2 ≤ j) (by
    intro _ t j
    exact ((current.pull t).mem j).imp (((i.pull t).le j).iff fun _ ↦ Iff.rfl))
  refine current.len.mask fun _ t j ↦ ?_
  refine ((least.pull t).conj ((current.pull t).mem j)).iff fun w ↦ ?_
  unfold cell
  split
  · rename_i h
    exact ⟨And.right,fun hj ↦ ⟨h,hj⟩⟩
  · rename_i h
    exact ⟨fun z ↦ (h z.1).elim,fun z ↦ (notMem_empty _ z).elim⟩

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)}
    {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r}

theorem sum_bit (i : Fin r) (z : Fin r → Bits r) :
    (∑ j, keep (cell D P j) (z j)) i ≠ 0 ↔ ∃ j, i ∈ cell D P j ∧ z j i ≠ 0 := by
  obtain ⟨_,dis,cov,_⟩ := cells D P
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp
    (show i ∈ univ.biUnion (cell D P) by rw [cov]; exact mem_univ _)
  have uniq (a) (ha : i ∈ cell D P a) : a = j := by
    by_contra ne
    exact disjoint_left.mp (dis _ _ ne) ha hj
  rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ _)]
  · simp only [keep,hj,↓reduceIte]
    refine ⟨fun h ↦ ⟨j,hj,h⟩,?_⟩
    rintro ⟨a,ha,h⟩
    rwa [← uniq a ha]
  intro a _ ne
  simp [keep,mt (uniq a) ne]

section

variable {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)}
    {x : ∀ i, Fin (r i) → Fin (1+(n i+n i)) → Bits (r i)} {u : ∀ i, Fin (r i)} {j : ∀ i, Fin (n i)}

private theorem externalCode (src : SP E (fun i ↦ input (D i) (P i)))
    (pos : SP E (fun i ↦ PathSlots.positions (x i)))
    (row : SP E (fun i ↦ .idx (u i).val)) (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((∑ a, keep (cell (D i) (P i) a) (segment (x i a) (j i)))
      (u i) ≠ 0))) := by
  have masks := cellsCode src
  refine (masks.len.any (R := fun i a ↦ u i ∈ cell (D i) (P i) a ∧
    segment (x i a) (j i) (u i) ≠ 0) ?_).iff fun _ ↦ (sum_bit ..).symm
  intro F t a
  have seq := (pos.pull t).get (i := fun i ↦ i.2) a
  have left := seq.get (i := fun i ↦ start (j i.1)) ((Run.one F).add (col.pull t))
  have right := seq.get (i := fun i ↦ finish (j i.1))
    ((Run.one F).add ((src.fst.snd.fst.pull t).add (col.pull t)))
  exact (((masks.pull t).get (i := fun i ↦ i.2) a).mem (i := fun i ↦ u i.1) (row.pull t)).conj
    ((difference right left).get (i := fun i ↦ u i.1) (row.pull t))

theorem paintCode : PaintCode := by
  intro Ω E r n k p D P x src pos
  have mat := src.fst.snd.snd
  refine mat.len.vec fun _ t u ↦ ?_
  have old := (mat.pull t).get (i := fun i ↦ i.2) u
  refine old.len.vec fun F l j ↦ ?_
  have bit := externalCode (E := F) (u := fun i ↦ i.1.2) (j := fun i ↦ i.2)
    (src.pull (l.trans t)) (pos.pull (l.trans t)) (u.pull l) j
  have inside := (src.snd.fst.fst.pull (l.trans t)).mem j
  refine (inside.ite ((old.pull l).get (i := fun i ↦ i.2) j) bit).congr fun i ↦ ?_
  simp only [paint,Matrix.of_apply,transpose_apply]
  split <;> rfl

end

end GroupOptimization.GeneralDeltaIP.PathPlacement
