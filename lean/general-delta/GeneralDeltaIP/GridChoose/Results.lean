import GeneralDeltaIP.GridChoose.Basic

/-! # Preserving columns under further contractions

Vanishing overlap with the terminal set also gives vanishing overlap
with its hull, so every rank needed to read earlier columns is unchanged.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

namespace ColumnChoice

variable {E : Type} [Fintype E] {U : Space E} {Y B S L : Set E}

theorem keep (skew : overlap U B Y = 0) (sub : S ⊆ hull U Y) :
    rk (center U B) S = rk U S := by
  have zero : overlap U (hull U Y) B = 0 := by
    have lo := Linking.mono U (Set.union_subset_union_left B (sub_hull U Y))
    rw [overlap_comm,overlap_zero_iff] at skew
    rw [overlap,rank_hull]
    exact Nat.sub_eq_zero_of_le (skew.symm.trans_le lo)
  have localZero := Nat.eq_zero_of_le_zero ((overlap_mono U sub Set.Subset.rfl).trans_eq zero)
  have eq := (overlap_zero_iff _ _ _).mp localZero
  rw [← Outside.pin_rank] at eq
  exact Nat.add_right_cancel eq

theorem quotient (skew : overlap U B Y = 0) (span : L ⊆ hull U Y) (sub : S ⊆ Y) :
    rk (center (center U B) S) L = rk (center U S) L := by
  have ss := sub.trans (sub_hull U Y)
  have before := Outside.pin_rank U S L
  have after := Outside.pin_rank (center U B) S L
  rw [keep skew ss,keep skew (Set.union_subset span ss)] at after
  exact Nat.add_right_cancel (after.trans before.symm)

end ColumnChoice

theorem keepColumns : KeepColumns := by
  intro E _ U P B dir skew
  have rank {S : Set E} (sub : S ⊆ ⋃₀ P) : rk (center U B) S = rk U S :=
    ColumnChoice.keep skew (sub.trans (sub_hull U _))
  constructor
  · refine ⟨dir.toPieces,?_,?_⟩
    · intro C c
      have inc := Set.subset_sUnion_of_mem c
      refine ⟨(rank inc).trans_lt (dir.circuit C c).dep,fun S ss ↦ ?_⟩
      exact (rank (ss.1.trans inc)).trans ((dir.circuit C c).minimal S ss)
    intro C c
    have left := Set.subset_sUnion_of_mem c
    have right : ⋃₀ (P \ {C}) ⊆ ⋃₀ P := Set.sUnion_mono Set.sdiff_subset
    rw [overlap, rank left, rank right, rank (Set.union_subset left right)]
    exact dir.skew C c
  intro C D L pair
  refine ⟨pair.off,?_,?_,?_⟩
  · rw [hull_center]
    exact pair.span.trans (hull_mono U Set.subset_union_left)
  · exact (ColumnChoice.quotient skew pair.span Set.sdiff_subset).trans pair.first
  · exact (ColumnChoice.quotient skew pair.span Set.sdiff_subset).trans pair.last

end GroupOptimization.GeneralDeltaIP.Grid
