import GeneralDeltaChallenges.BoxFinish
import TrimodularIP.SearchCode.Binary
import GroupOptimization.Minimization.Selection

/-! # Selecting the highest-value successful rounding branch -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Finset Matrix GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

private theorem winner {n m : ℕ} (w : Fin n → ℤ) (v : Fin m → Result n)
    (live : ∃ j, (v j).ok) : ∃ j, ∀ k, above w (v j) (v k) := by
  have ne : (univ.filter fun j ↦ (v j).ok).Nonempty := by
    obtain ⟨j, valid⟩ := live
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, valid⟩⟩
  obtain ⟨j, hj, best⟩ := exists_max_image _ (fun k ↦ w ⬝ᵥ (v k).x) ne
  exact ⟨j, fun k ok ↦ ⟨(mem_filter.mp hj).2, best k (mem_filter.mpr ⟨mem_univ _, ok⟩)⟩⟩

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    {v : ∀ i, Fin (m i) → Result (n i)}

private theorem scoreCode {E : Env Ω} {x : ∀ i, Fin (n i) → ℤ}
    (weights : SP E (fun i ↦ .integerVector (w i)))
    (point : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .rat (w i ⬝ᵥ x i : ℤ)) :=
  (weights.dot point).congr fun _ ↦ by simp [dotProduct]

private theorem aboveCode {E : Env Ω} {x y : ∀ i, Result (n i)}
    (weights : SP E (fun i ↦ .integerVector (w i)))
    (left : SP E (fun i ↦ (x i).encode))
    (right : SP E (fun i ↦ (y i).encode)) :
    SP E (fun i ↦ .bit (decide (above (w i) (x i) (y i)))) := by
  have le := (scoreCode weights right.snd).leQ (scoreCode weights left.snd)
  exact (right.fst.imp (left.fst.conj le)).iff fun _ ↦ by simp only [above, succeeds, Int.cast_le]

private theorem winnerCode {E : Env Ω}
    (weights : SP E (fun i ↦ .integerVector (w i)))
    (data : SP E (fun i ↦ results (v i)))
    (live : ∀ i, ∃ j, (v i j).ok) :
    SP E (fun i ↦ (v i (pick (winner (w i) (v i) (live i)))).encode) := by
  have idx := data.len.selectIndex (R := fun i j ↦ ∀ k, above (w i) (v i j) (v i k))
    (fun i ↦ winner (w i) (v i) (live i)) ?_
  · exact data.get idx
  intro _ l j
  have entry := (data.pull l).get (i := fun i ↦ i.2) j
  refine (data.len.pull l).all (R := fun i k ↦ above (w i.1) (v i.1 i.2) (v i.1 k))
    fun _ r k ↦ ?_
  exact aboveCode (weights.pull (r.trans l)) (entry.pull r)
    ((data.pull (r.trans l)).get (i := fun i ↦ i.2) k)

theorem firstCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ .integerVector (w i)))
    (data : Binary src (fun i ↦ results (v i))) :
    ∃ a : ∀ i, Result (n i), (∀ i, first (w i) (v i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode) := by
  let live := fun i ↦ ∃ j, (v i j).ok
  let a := fun i ↦ if h : live i then v i (pick (winner (w i) (v i) h)) else ⟨False, 0⟩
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
    refine Binary.map (seed.pull π) (weights.pull π) fun E h ↦ ?_
    have zero : SP E (fun i ↦ Value.integerVector (0 : Fin (n (π i)) → ℤ)) :=
      h.len.vector fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp
    exact ((Run.no E).both zero).congr fun i ↦ by
      unfold a
      rw [dite_eq_right i.property]
      simp [Result.encode]

end GroupOptimization.GeneralDeltaIP.Stable.Box
