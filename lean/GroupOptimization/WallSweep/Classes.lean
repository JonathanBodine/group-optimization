module

public import GroupOptimization.WallSweep.Intervals
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset

/-!
# Choosing ordered intervals and their paths

The line indices may be arbitrary. The intervals are listed in order
of increasing time, including the intervals reserved for spare paths.
Only the upper endpoint needs to be stable on a line in the second
orientation, since the rows themselves have monotone time.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Sweep

open Finset

variable {z n d h u r : ℕ}

/-- Select k members of one color, in their original order. -/
theorem common_color {α : Type*} [Fintype α] [Nonempty α] (c : Fin n → α)
    (S : Finset (Fin n)) (k : ℕ) (size : Fintype.card α * k ≤ S.card) :
    ∃ e : Fin k ↪o Fin n, (∀ i, e i ∈ S) ∧ ∃ a, ∀ i, c (e i) = a := by
  classical
  obtain ⟨a,_,ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun j (_ : j ∈ S) ↦ mem_univ (c j)) univ_nonempty (by simpa only [card_univ] using size)
  obtain ⟨B,hb,he⟩ := exists_subset_card_eq ha
  have ok i := mem_filter.mp (hb (B.orderEmbOfFin_mem he i))
  exact ⟨B.orderEmbOfFin he,fun i ↦ (ok i).1,a,fun i ↦ (ok i).2⟩

/-- At least h distinct colors when there are at least u·h entries
and each color occurs fewer than u times. -/
theorem distinct_colors (c : Fin z → Fin d) (hu : 0 < u) (hz : u*h ≤ z)
    (few : ∀ i, (univ.filter fun j ↦ c j = i).card < u) :
    ∃ e : Fin h ↪ Fin z, StrictMono (fun i ↦ c (e i)) := by
  let S := univ.image c
  have hs : h ≤ S.card := by
    by_contra! lt
    have size : S.card * u < (univ : Finset (Fin z)).card := by
      rw [card_univ,Fintype.card_fin,Nat.mul_comm]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt hu) hz
    obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun j hj ↦ mem_image_of_mem c hj) size
    exact (few i).not_ge hi.le
  obtain ⟨B,hb,he⟩ := exists_subset_card_eq hs
  choose e _ eq using fun i ↦ mem_image.mp (hb (B.orderEmbOfFin_mem he i))
  have mono : StrictMono (fun i ↦ c (e i)) := by
    intro i j lt
    change c (e i) < c (e j)
    rw [eq,eq]
    exact (B.orderEmbOfFin he).strictMono lt
  exact ⟨⟨e,fun _ _ h ↦ mono.injective (congrArg c h)⟩,mono⟩

/-- Whole lines and a different transversal for every ordered interval,
with the minimum mark on each selected line lying in that interval. -/
structure Strips (f : Fin z → Fin n → ℤ) (u h : ℕ) where
  line : Fin u ↪ Fin z
  path : Fin h ↪ Fin n
  left : Fin h → ℤ
  right : Fin h → ℤ
  ordered : Separated left right
  marks : ∀ i j, left i < f (line j) (path i) ∧ f (line j) (path i) ≤ right i

/-- Many completed intervals give lines from the rows. In each interval
exclude only the columns meeting its two exceptional sets. -/
theorem many (f : Fin z → Fin n → ℤ) (bad : ℤ → Finset (Fin n))
    (hs : ∀ t, (bad t).card ≤ r) (a b : Fin d → ℤ) (sep : Separated a b)
    (hu : 0 < u) (hh : 0 < h) (size : 2^z * h ≤ d)
    (full : ∀ k, 2*r < (qualified f u (a k) (b k)).card) :
    ∃ S : Strips f u h, ∀ i, S.path i ∉ bad (S.left i) ∧ S.path i ∉ bad (S.right i) := by
  have pick k : ∃ j, u ≤ (rows f j (a k) (b k)).card ∧ j ∉ bad (a k) ∧ j ∉ bad (b k) := by
    have ct := (card_union_le (bad (a k)) (bad (b k))).trans (Nat.add_le_add (hs _) (hs _))
    obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt ct (show r+r < _ by simpa only [two_mul] using full k))
    exact ⟨j,mem_qualified.mp hj,fun ht ↦ hj' (mem_union_left _ ht),
      fun ht ↦ hj' (mem_union_right _ ht)⟩
  choose c enough clean using pick
  let color k := rows f (c k) (a k) (b k)
  obtain ⟨e,_,A,he⟩ := common_color color univ h (by simpa using size)
  have large : u ≤ A.card := (he ⟨0,hh⟩) ▸ enough _
  obtain ⟨B,sub,ct⟩ := exists_subset_card_eq large
  let line := B.orderEmbOfFin ct
  have mark (i : Fin h) (j : Fin u) :
      a (e i) < f (line j) (c (e i)) ∧ f (line j) (c (e i)) ≤ b (e i) := by
    apply mem_rows.mp
    change line j ∈ color (e i)
    rw [he]
    exact sub (B.orderEmbOfFin_mem _ j)
  have diff (i k : Fin h) (lt : i < k) : c (e i) ≠ c (e k) := by
    intro same
    have hi := (mark i ⟨0,hu⟩).2
    rw [same] at hi
    exact (mark k ⟨0,hu⟩).1.not_ge (hi.trans (sep _ _ (e.strictMono lt)))
  have inj : Function.Injective (fun i ↦ c (e i)) := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun gt ↦ diff j i gt eq.symm)
      (le_of_not_gt fun gt ↦ diff i j gt eq)
  exact ⟨⟨line.toEmbedding,⟨_,inj⟩,a ∘ e,b ∘ e,
    fun _ _ lt ↦ sep _ _ (e.strictMono lt), mark⟩,fun i ↦ clean (e i)⟩

end GroupOptimization.WallBridge.Sweep
