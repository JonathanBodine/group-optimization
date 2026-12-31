import GeneralDeltaIP.CutReduction.Scope

/-! # Removing the linear price

A residual offer is the original tag minus the price of the trace.
Adding a tiny high transfer preserves these offers whenever the result
is tiny. Passing through the intersection connects any two cuts agreeing
on the low scope.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]
variable {T : TransferTable G} {c : Fin 3 → V} {X Y : Finset V}
  {s t : Transfer} {a b : Tag G}

def offers (T : TransferTable G) (t : Transfer) : Finset (Tag G) :=
  (T.finite t).toFinset.image (fun b ↦ b - T.price t)

theorem mem_offers : a ∈ offers T t ↔ T.allow t (a + T.price t) := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    rw [sub_add_cancel]
    exact (T.finite t).mem_toFinset.mp hb
  intro h
  exact mem_image.mpr ⟨_, (T.finite t).mem_toFinset.mpr h, add_sub_cancel_right ..⟩

theorem offers_zero (T : TransferTable G) : 0 ∈ offers T 0 := by
  rw [mem_offers, map_zero, add_zero]
  exact T.zero

theorem offers_add (ha : a ∈ offers T s) (hb : b ∈ offers T t) (st : Tiny (s + t)) :
    a + b ∈ offers T (s + t) := by
  rw [mem_offers, map_add, add_add_add_comm]
  exact T.add _ _ _ _ (mem_offers.mp ha) (mem_offers.mp hb) st

private theorem transport (high : t - s ∈ T.high) (ht : Tiny t) (small : Tiny (t - s)) :
    offers T s ⊆ offers T t := by
  have pure : 0 ∈ offers T (t - s) := by
    rw [mem_offers, zero_add]
    exact T.pure _ high small
  intro a ha
  simpa using offers_add ha pure (by simpa using ht)

private theorem via_inter (same : X ∩ low T c = Y ∩ low T c) :
    offers T (trace c X) = offers T (trace c (X ∩ Y)) := by
  have hi := free_diff same
  have sm : Tiny (trace c X - trace c (X ∩ Y)) := by rw [diff]; exact tiny _ _
  apply Subset.antisymm
  · refine transport ?_ (tiny _ _) ?_
    · rw [← neg_sub]
      exact T.high.neg_mem hi
    · rw [← neg_sub]
      intro j
      simpa only [Pi.neg_apply, abs_neg] using sm j
  exact transport hi (tiny _ _) sm

theorem depends (same : X ∩ low T c = Y ∩ low T c) :
    offers T (trace c X) = offers T (trace c Y) := by
  rw [via_inter same, via_inter same.symm, inter_comm Y X]

end GroupOptimization.GeneralDeltaIP.Packing.CutReduction
