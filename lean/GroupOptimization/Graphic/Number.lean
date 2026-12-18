module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Renumbering retained entries

The index for a retained entry counts strictly smaller retained
indices. Its rank characterization gives an arithmetic program
independently of how Lean implements the ordering isomorphism.
-/

@[expose] public section

namespace GroupOptimization.Graphic

open Finset

variable {n : ℕ}

def nth (S : Finset (Fin n)) : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl

theorem nth_mem (S : Finset (Fin n)) (i : Fin S.card) : nth S i ∈ S :=
  S.orderEmbOfFin_mem rfl i

theorem exists_nth {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) :
    ∃ i, nth S i = a := by
  change a ∈ Set.range (S.orderEmbOfFin rfl)
  rw [range_orderEmbOfFin]
  exact ha

theorem rank_nth (S : Finset (Fin n)) (i : Fin S.card) :
    (S.filter fun a ↦ a < nth S i).card = i.val := by
  have he : S.filter (fun a ↦ a < nth S i) = (Iio i).map (nth S).toEmbedding := by
    ext a
    constructor
    · intro h
      obtain ⟨ha,hi⟩ := mem_filter.mp h
      obtain ⟨j,rfl⟩ := exists_nth ha
      exact mem_map.mpr ⟨j,mem_Iio.mpr ((nth S).lt_iff_lt.mp hi),rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨nth_mem _ _,(nth S).strictMono (mem_Iio.mp hj)⟩
  rw [he,card_map,Fin.card_Iio]

theorem nth_iff (S : Finset (Fin n)) (i : Fin S.card) (a : Fin n) :
    a = nth S i ↔ a ∈ S ∧ (S.filter fun b ↦ b < a).card = i.val := by
  constructor
  · rintro rfl
    exact ⟨nth_mem _ _,rank_nth _ _⟩
  · rintro ⟨ha,h⟩
    obtain ⟨j,rfl⟩ := exists_nth ha
    rw [rank_nth] at h
    exact congrArg (nth S) (Fin.ext h)

end GroupOptimization.Graphic
