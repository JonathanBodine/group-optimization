import GeneralDeltaChallenges.FarmJoin
import GeneralDeltaIP.BitPrograms.Results
import TrimodularIP.SearchCode.Binary
import GroupOptimization.Minimization.Selection

/-! # Computing the maximum of a possibly empty table of successful bids -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm

open Finset Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

private def above {n s : ℕ} {F : Farm n s} (x y : F.Bid) := y.yes → F.beats x y.word

private theorem winner {n s m : ℕ} {F : Farm n s} (v : Fin m → F.Bid)
    (live : ∃ j, (v j).yes) : ∃ j, ∀ k, above (v j) (v k) := by
  have ne : (univ.filter fun j ↦ (v j).yes).Nonempty := by
    obtain ⟨j, valid⟩ := live
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, valid⟩⟩
  obtain ⟨j, hj, best⟩ := exists_max_image _ (fun k ↦ F.price (v k).word) ne
  exact ⟨j, fun k ok ↦ ⟨(mem_filter.mp hj).2, best k (mem_filter.mpr ⟨mem_univ _, ok⟩)⟩⟩

variable {Ω : Type} {src : Ω → Value} {n s m : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
    {v : ∀ i, Fin (m i) → (F i).Bid}

private theorem priceCode {E : Env Ω} {x : ∀ i, (F i).Word}
    (farm : SP E (fun i ↦ (F i).input))
    (point : SP E (fun i ↦ (F i).encode (x i))) :
    SP E (fun i ↦ .rat ((F i).price (x i))) := by
  have terms : SP E (fun i ↦ .rats (fun j ↦ (((F i).site j).w ⬝ᵥ x i j : ℤ))) := by
    refine farm.snd.fst.len.vector fun _ l j ↦ ?_
    have site := (farm.snd.fst.pull l).get (i := fun i ↦ i.2) j
    have word := (point.pull l).get (i := fun i ↦ i.2) j
    exact (site.snd.snd.snd.snd.snd.dot word).congr fun _ ↦ by simp [dotProduct]
  exact terms.sumQArray.congr fun i ↦ by simp [price]

private theorem aboveCode {E : Env Ω} {x y : ∀ i, (F i).Bid}
    (farm : SP E (fun i ↦ (F i).input))
    (left : SP E (fun i ↦ (x i).input))
    (right : SP E (fun i ↦ (y i).input)) :
    SP E (fun i ↦ .bit (decide (above (x i) (y i)))) := by
  have le := (priceCode farm right.snd).leQ (priceCode farm left.snd)
  exact (right.fst.imp (left.fst.conj le)).iff fun _ ↦ by simp only [above, beats, Int.cast_le]

private theorem winnerCode {E : Env Ω}
    (farm : SP E (fun i ↦ (F i).input))
    (data : SP E (fun i ↦ .vec (m i) fun j ↦ (v i j).input))
    (live : ∀ i, ∃ j, (v i j).yes) :
    SP E (fun i ↦ (v i (pick (winner (v i) (live i)))).input) := by
  have idx := data.len.selectIndex (R := fun i j ↦ ∀ k, above (v i j) (v i k))
    (fun i ↦ winner (v i) (live i)) ?_
  · exact data.get idx
  intro _ l j
  have entry := (data.pull l).get (i := fun i ↦ i.2) j
  refine (data.len.pull l).all (R := fun i k ↦ above (v i.1 i.2) (v i.1 k))
    fun _ r k ↦ ?_
  exact aboveCode (farm.pull (r.trans l)) (entry.pull r)
    ((data.pull (r.trans l)).get (i := fun i ↦ i.2) k)

private theorem firstCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (farm : Binary src (fun i ↦ (F i).input))
    (data : Binary src (fun i ↦ .vec (m i) fun j ↦ (v i j).input)) :
    ∃ a : ∀ i, (F i).Bid, (∀ i, ((a i).yes → ∃ j, v i j = a i) ∧
      ∀ j, above (a i) (v i j)) ∧ Binary src (fun i ↦ (a i).input) := by
  let live := fun i ↦ ∃ j, (v i j).yes
  let a := fun i ↦ if h : live i then v i (pick (winner (v i) h)) else ⟨False, 0⟩
  refine ⟨a, ?_, ?_⟩
  · intro i
    unfold a
    split
    · next h => exact ⟨fun _ ↦ ⟨_, rfl⟩, pick_spec (winner (v i) h)⟩
    · next h => exact ⟨fun bad ↦ bad.elim, fun j ok ↦ (h ⟨j, ok⟩).elim⟩
  have test : Binary src (fun i ↦ .bit (decide (live i))) := by
    refine Binary.map seed data fun _ h ↦ ?_
    exact h.len.any (R := fun i j ↦ (v i j).yes)
      fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).fst
  refine Binary.split (C := live) test ?_ ?_
  · let π := Subtype.val (p := live)
    refine Binary.map (seed.pull π) ((farm.pair data).pull π) fun _ h ↦ ?_
    exact (winnerCode h.fst h.snd (fun i ↦ i.property)).congr fun i ↦ by
      unfold a
      rw [dite_eq_left i.property]
  · let π := Subtype.val (p := fun i ↦ ¬ live i)
    refine Binary.map (seed.pull π) (farm.pull π) fun E h ↦ ?_
    have zero : SP E (fun i ↦ (F (π i)).encode 0) := by
      refine h.snd.fst.len.vec fun _ l j ↦ ?_
      have site := (h.snd.fst.pull l).get (i := fun i ↦ i.2) j
      exact site.snd.snd.snd.snd.snd.len.vector fun D _ _ ↦
        (Run.zeroQ D).congr fun _ ↦ by simp
    exact ((Run.no E).both zero).congr fun i ↦ by
      unfold a
      rw [dite_eq_right i.property]
      simp [Bid.input, π]

theorem mergeTable {b : ∀ u : Steps m, (F u.1).Bid}
    (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (farm : BitData src (fun i ↦ (F i).input))
    (count : BitData src (fun i ↦ .idx (m i)))
    (code : BitData (fun u : Steps m ↦ .pair (src u.1) (.idx u.2.val)) (fun u ↦ (b u).input)) :
    ∃ a : ∀ i, (F i).Bid, BitData src (fun i ↦ (a i).input) ∧
      ∀ i, ((a i).yes → ∃ j, b ⟨i,j⟩ = a i) ∧
        ∀ j x, (F i).beats (b ⟨i,j⟩) x → (F i).beats (a i) x := by
  let list := fun i (j : Fin (m i)) ↦ b ⟨i,j⟩
  have table : Binary src (fun i ↦ .vec (m i) fun j ↦ (list i j).input) :=
    Binary.tab (bitData_iff.mp count) (bitData_iff.mp code)
  obtain ⟨a,win,out⟩ := firstCode (v := list) (bitData_iff.mp seed) (bitData_iff.mp farm) table
  refine ⟨a, bitData_iff.mpr out, fun i ↦ ⟨(win i).1, ?_⟩⟩
  intro j x beats
  obtain ⟨yes, le⟩ := (win i).2 j beats.1
  exact ⟨yes, beats.2.trans le⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm
