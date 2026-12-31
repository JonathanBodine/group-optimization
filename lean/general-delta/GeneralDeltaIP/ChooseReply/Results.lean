import GeneralDeltaIP.ChooseReply.Compare

/-! # Selecting a maximum-weight valid reply from an array -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

private theorem winner {V : Type} {m : ℕ} (w : V → ℤ) (v : Fin m → Reply V)
    (live : ∃ j, (v j).ok) : ∃ j, ∀ k, Above w (v j) (v k) := by
  have ne : (univ.filter fun j ↦ (v j).ok).Nonempty := by
    obtain ⟨j, valid⟩ := live
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, valid⟩⟩
  obtain ⟨j, hj, best⟩ := exists_max_image _ (fun k ↦ ∑ i ∈ (v k).chosen, w i) ne
  exact ⟨j, fun k ok ↦ ⟨(mem_filter.mp hj).2, best k (mem_filter.mpr ⟨mem_univ _, ok⟩)⟩⟩

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    {v : ∀ i, Fin (m i) → Reply (Fin (n i))}

private theorem winnerCode {E : Env Ω}
    (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (data : SP E (fun i ↦ answers (Numbering.fin (n i)) (v i)))
    (live : ∀ i, ∃ j, (v i j).ok) :
    SP E (fun i ↦ (v i (pick (winner (w i) (v i) (live i)))).encode (Numbering.fin (n i))) := by
  have idx := data.len.selectIndex (R := fun i j ↦ ∀ k, Above (w i) (v i j) (v i k))
    (fun i ↦ winner (w i) (v i) (live i)) ?_
  · exact data.get idx
  intro _ l j
  have entry := (data.pull l).get (i := fun i ↦ i.2) j
  refine (data.len.pull l).all (R := fun i k ↦ Above (w i.1) (v i.1 i.2) (v i.1 k))
    fun _ r k ↦ ?_
  exact aboveCode (weights.pull (r.trans l)) (entry.pull r)
    ((data.pull (r.trans l)).get (i := fun i ↦ i.2) k)

theorem firstCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (data : Binary src (fun i ↦ answers (Numbering.fin (n i)) (v i))) :
    ∃ a : ∀ i, Reply (Fin (n i)), (∀ i, First (w i) (v i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) := by
  let live := fun i ↦ ∃ j, (v i j).ok
  let a := fun i ↦ if h : live i then v i (pick (winner (w i) (v i) h)) else failure (Fin (n i))
  refine ⟨a, ?_, ?_⟩
  · intro i
    unfold a
    split
    · next h => exact ⟨fun _ ↦ ⟨_, rfl⟩, pick_spec (winner (w i) (v i) h)⟩
    · next h => exact ⟨fun bad ↦ bad.elim, fun j ok ↦ (h ⟨j, ok⟩).elim⟩
  have test : Binary src (fun i ↦ .bit (decide (live i))) := by
    refine Binary.map seed data fun _ h ↦ ?_
    exact h.len.any (R := fun i j ↦ (v i j).ok)
      fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).fst
  refine Binary.split (C := live) test ?_ ?_
  · let π := Subtype.val (p := live)
    refine Binary.map (seed.pull π) ((weights.pair data).pull π) fun _ h ↦ ?_
    exact (winnerCode h.fst h.snd (fun i ↦ i.property)).congr fun i ↦ by
      unfold a
      rw [dite_eq_left i.property]
  · let π := Subtype.val (p := fun i ↦ ¬ live i)
    have size : Binary src (fun i ↦ .idx (n i)) := Binary.map seed weights fun _ h ↦ h.len
    exact (failCode (seed.pull π) (size.pull π)).congr fun i ↦ by
      unfold a
      rw [dite_eq_right i.property]

theorem pairCode {x y : ∀ i, Reply (Fin (n i))}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (left : Binary src (fun i ↦ (x i).encode (Numbering.fin (n i))))
    (right : Binary src (fun i ↦ (y i).encode (Numbering.fin (n i)))) :
    ∃ a : ∀ i, Reply (Fin (n i)),
      (∀ i, ((a i).ok → a i = x i ∨ a i = y i) ∧
        Above (w i) (a i) (x i) ∧ Above (w i) (a i) (y i)) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) := by
  let pair := fun i (j : Fin 2) ↦ if j.val = 0 then x i else y i
  have data : Binary src (fun i ↦ answers (Numbering.fin (n i)) (pair i)) := by
    refine Binary.map seed (left.pair right) fun E h ↦ ?_
    refine (Run.const E 2).vec fun F l j ↦ ?_
    exact ((j.eq (Run.zero F)).ite (h.fst.pull l) (h.snd.pull l)).congr fun i ↦ by
      unfold pair
      split <;> rfl
  obtain ⟨a, spec, code⟩ := firstCode seed weights data
  refine ⟨a, fun i ↦ ⟨?_, (spec i).2 0, (spec i).2 1⟩, code⟩
  intro valid
  obtain ⟨j, eq⟩ := (spec i).1 valid
  rw [← eq]
  unfold pair
  split <;> simp

end GroupOptimization.GeneralDeltaIP.Stable
