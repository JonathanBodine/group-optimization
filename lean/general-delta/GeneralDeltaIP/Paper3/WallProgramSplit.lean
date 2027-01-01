import GeneralDeltaIP.Paper3.WallProgramCrop

/-! # Implementing both disjoint square cuts by mask scans -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot

variable {Ω : Type} {E : Env Ω} {m v : Ω → ℕ} {k : ℕ}
    {G : Ω → Host} {u : ∀ i, Node (G i) (k+1)}

theorem unionTest {R : ∀ i, Grid.Vertex (m i) → Set (Fin (v i))} {z : ∀ i, Fin (v i)}
    (g : SP E fun i ↦ bags (R i)) (x : SP E fun i ↦ .idx (z i).val) :
    SP E fun i ↦ .bit (decide (z i ∈ ⋃ p, R i p)) := by
  have t := g.len.any (R := fun i j ↦ ∃ h, z i ∈ R i (j,h)) fun _ l j ↦
    (g.len.pull l).any (R := fun i h ↦ z i.1 ∈ R i.1 (i.2,h)) fun _ p h ↦
      (((((g.pull l).get (i := fun i ↦ i.2) j).pull p).get
        (i := fun i ↦ i.2) h).mem ((x.pull l).pull p)).iff fun _ ↦ by simp
  exact t.iff fun i ↦ by simp

theorem squareCode (rhs : Bool) (U : SP E fun i ↦ (u i).data) :
    SP E fun i ↦ ((u i).squareCrop rhs).data := by
  let R := fun i ↦ (u i).grid.val ∘ move (Node.fit (G i) k rhs)
  have t : SP E (fun i ↦ .idx (G i).t) := U.fst.fst.snd
  have w : SP E (fun i ↦ .idx (Search.stage (G i).t k)) :=
    (Run.const E (18^k)).mul ((Run.const E 4).mul t)
  have d : SP E (fun i ↦ .idx (Node.shift k (G i).t rhs)) := by
    cases rhs
    · exact Run.zero E
    exact w.add (Run.one E)
  have sub : SP E (fun i ↦ bags (R i)) := by
    refine (w.add (Run.one E)).vec fun _ l j ↦ ((w.add (Run.one E)).pull l).vec fun _ p h ↦ ?_
    have row := (U.snd.snd.pull (p.trans l)).get
      (i := fun i ↦ (move (Node.fit (G i.1.1) k rhs) (i.1.2,i.2)).1)
      (((d.pull l).add j).pull p)
    exact row.get (i := fun i ↦ (move (Node.fit (G i.1.1) k rhs) (i.1.2,i.2)).2) h
  let S := fun i ↦ inside ((G i).a ∘ (u i).f) ((G i).b ∘ (u i).f) (⋃ p, R i p)
  have msk : SP E (fun i ↦ .mask (S i).toFinset) := by
    have A := compose (a := fun i ↦ (G i).a) (f := fun i ↦ (u i).f) U.fst.snd.fst U.snd.fst
    have B := compose (a := fun i ↦ (G i).b) (f := fun i ↦ (u i).f) U.fst.snd.snd U.snd.fst
    refine A.len.mask fun _ l j ↦ ?_
    have a := unionTest (z := fun i : Steps (fun w ↦ (u w).n) ↦ (G i.1).a ((u i.1).f i.2)) (sub.pull l)
      ((A.pull l).get (i := fun i ↦ i.2) j)
    have b := unionTest (z := fun i : Steps (fun w ↦ (u w).n) ↦ (G i.1).b ((u i.1).f i.2)) (sub.pull l)
      ((B.pull l).get (i := fun i ↦ i.2) j)
    exact (a.conj b).iff fun i ↦ by rw [Set.mem_toFinset]; rfl
  exact (msk.orderedIndices (r := fun i ↦ (S i).toFinset.card) (fun _ ↦ rfl)).both sub

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
