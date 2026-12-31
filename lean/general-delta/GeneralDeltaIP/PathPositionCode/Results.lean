import GeneralDeltaChallenges.PathPositions
import GeneralDeltaIP.ReachCode.VisitCode

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset GroupSFM GroupSFM.Machine Stable PathTest TreePaths
open scoped Classical

private def steps {r : ℕ} (T : TreeEdges r) (i : Fin r) :
    Finset (Fin (r+1) × Fin (r+1)) :=
  {e | ∃ k, k ≠ i ∧ ((T.tail k = e.1 ∧ T.head k = e.2) ∨
    (T.tail k = e.2 ∧ T.head k = e.1))}

private theorem connected {r : ℕ} (T : TreeEdges r) (i : Fin r) (x y : Fin (r+1)) :
    CanReach (steps T i) x y ↔ T.joined {k | k ≠ i} x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ edge ih =>
      refine .trans _ _ _ ih ?_
      obtain ⟨k,ne,eq⟩ := (mem_filter.mp edge).2
      rcases eq with ⟨a,b⟩ | ⟨a,b⟩
      · exact .rel _ _ ⟨k,ne,a,b⟩
      · exact .symm _ _ (.rel _ _ ⟨k,ne,a,b⟩)
  · intro h
    suffices CanReach (steps T i) x y ∧ CanReach (steps T i) y x from this.1
    unfold CanReach
    induction h with
    | refl => exact ⟨.refl,.refl⟩
    | rel u v edge =>
      obtain ⟨k,ne,rfl,rfl⟩ := edge
      exact ⟨.single (mem_filter.mpr ⟨mem_univ _,k,ne,.inl ⟨rfl,rfl⟩⟩),
        .single (mem_filter.mpr ⟨mem_univ _,k,ne,.inr ⟨rfl,rfl⟩⟩)⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ left right =>
      exact ⟨left.1.trans right.1,right.2.trans left.2⟩

variable {Ω : Type} {E : Env Ω} {r : Ω → ℕ} {T : ∀ i, TreeEdges (r i)}
    {d : ∀ i, Fin (r i)} {x y : ∀ i, Fin (r i+1)}

private theorem adjacentCode (data : SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)))
    (row : SP E (fun i ↦ .idx (d i).val)) (first : SP E (fun i ↦ .idx (x i).val))
    (last : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide ((x i,y i) ∈ steps (T i) (d i)))) := by
  refine (data.fst.len.any (R := fun i k ↦ k ≠ d i ∧
    (((T i).tail k = x i ∧ (T i).head k = y i) ∨
      ((T i).tail k = y i ∧ (T i).head k = x i))) ?_).iff fun i ↦ by simp [steps]
  intro _ l k
  have a := (data.fst.pull l).get (i := fun i ↦ i.2) k
  have b := (data.snd.pull l).get (i := fun i ↦ i.2) k
  have u := first.pull l
  have v := last.pull l
  exact (k.eqFin (row.pull l)).neg.conj
    (((a.eqFin u).conj (b.eqFin v)).disj ((a.eqFin v).conj (b.eqFin u)))

private theorem stepsCode (data : SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)))
    (row : SP E (fun i ↦ .idx (d i).val)) :
    SP E (fun i ↦ (Numbering.fin (r i+1)).edges (steps (T i) (d i))) := by
  have count := data.fst.len.add (Run.one E)
  unfold Numbering.edges Numbering.table Numbering.fin
  refine count.vec fun _ l u ↦ ?_
  refine (count.pull l).vec fun F m v ↦ ?_
  have edge := adjacentCode (E := F) (T := fun i ↦ T i.1.1) (d := fun i ↦ d i.1.1)
    (x := fun i ↦ i.1.2) (y := fun i ↦ i.2)
    (data.pull (m.trans l)) (row.pull (m.trans l)) (u.pull m) v
  exact edge.congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

private theorem positionEntry (data : SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)))
    (row : SP E (fun i ↦ .idx (d i).val)) (vertex : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .bit (decide (position (T i) (x i) (d i) ≠ 0))) := by
  have reach := Numbering.canReachCode (L := fun i ↦ Numbering.fin (r i+1))
    (s := fun _ ↦ 0) (t := x) (stepsCode (d := d) data row) (Run.zero E) vertex
  exact reach.neg.iff fun _ ↦ by simp [position,PathHit.cuts,connected]

theorem positionCode : PositionCode := by
  intro Ω E r T data
  refine (data.fst.len.add (Run.one E)).vec fun _ l v ↦ ?_
  refine (data.fst.len.pull l).vec fun F m j ↦ ?_
  exact positionEntry (E := F) (T := fun i ↦ T i.1.1) (x := fun i ↦ i.1.2)
    (d := fun i ↦ i.2) (data.pull (m.trans l)) j (v.pull m)

end GroupOptimization.GeneralDeltaIP.PathCube
