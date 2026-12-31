import GeneralDeltaIP.DisplayBranch.Reach
import GeneralDeltaIP.ReachCode.VisitCode

/-! # Reading a branch mask from the endpoint and occurrence tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

variable {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}

private theorem arcCode {j : ∀ i, Fin (k i)}
    (tree : SP E (fun i ↦ (S i).encode)) (edge : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (Numbering.fin (b i)).edges (arcs (S i).tree (j i))) := by
  have dim := tree.snd.len
  have links := tree.fst.snd
  unfold Numbering.edges Numbering.table Numbering.fin
  refine dim.vec fun _ l x ↦ ?_
  refine (dim.pull l).vec fun _ m y ↦ ?_
  refine ((links.len.pull (m.trans l)).any
    (R := fun (i : Steps (fun u : Steps b ↦ b u.1)) a ↦ a ≠ j i.1.1 ∧
      (((S i.1.1).tree.parent a = i.1.2 ∧ (S i.1.1).tree.child a = i.2) ∨
       ((S i.1.1).tree.child a = i.1.2 ∧ (S i.1.1).tree.parent a = i.2))) ?_).congr
    fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr (by simp [arcs]))
  intro _ t a
  have u := x.pull (t.trans m)
  have v := y.pull t
  have pair := (links.pull (t.trans (m.trans l))).get (i := fun i ↦ i.2) a
  have diff := (a.eq (edge.pull (t.trans (m.trans l)))).neg
  have left := (pair.fst.eq u).conj (pair.snd.eq v)
  have right := (pair.snd.eq u).conj (pair.fst.eq v)
  exact (diff.conj (left.disj right)).iff fun _ ↦ by simp [Fin.ext_iff]

theorem branchCode : BranchCode := by
  intro Ω E n b k S home j own dim tree edge
  have adj := arcCode (S := S) (j := j) tree edge
  have start := (tree.fst.snd.get (i := j) edge).snd
  refine dim.mask fun _ l a ↦ ?_
  refine ((tree.snd.len.pull l).any (R := fun (i : Steps n) u ↦
    ((S i.1).pos u i.2).isSome ∧ CanReach (arcs (S i.1).tree (j i.1))
      ((S i.1).tree.child (j i.1)) u) ?_).iff fun i ↦ ?_
  · intro F m u
    have p := (tree.snd.pull (m.trans l)).get (i := fun i ↦ i.2) u
    have hit := (p.snd.snd.fst.get (i := fun i ↦ i.1.2) (a.pull m)).fst
    have reached := Numbering.canReachCode (E := F) (L := fun i ↦ Numbering.fin (b i.1.1))
      (D := fun i ↦ arcs (S i.1.1).tree (j i.1.1))
      (s := fun i ↦ (S i.1.1).tree.child (j i.1.1)) (t := fun i ↦ i.2)
      (adj.pull (m.trans l)) (start.pull (m.trans l)) u
    exact ((hit.congr (fun _ ↦ by simp)).conj reached)
  simp only [branch,mem_filter,mem_univ,true_and]
  rw [reachBranch]
  constructor
  · rintro ⟨u,hu,h⟩
    rwa [(own i.1 i.2 u).mp hu]
  exact fun h ↦ ⟨_,(own i.1 _ _).mpr rfl,h⟩

end GroupOptimization.GeneralDeltaIP.DisplayTree
