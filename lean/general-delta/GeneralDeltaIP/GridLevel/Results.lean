import GeneralDeltaIP.GridLevel.Pair

/-! # Extracting blocks with a common overlap

Every block overlaps the pinned shore by either zero or one. Restricting
to a subfamily preserves skewness and the total overlap bound.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A : Set E} {P Q : Set (Set E)}

theorem Blocks.subset (h : Blocks U A P) (sub : Q ⊆ P) : Blocks U A Q := by
  have incl := Set.sUnion_mono sub
  refine ⟨⟨fun C c ↦ h.nonempty C (sub c),
    fun C c D d ↦ h.apart C (sub c) D (sub d)⟩, h.outside.mono_right incl,
    fun C c ↦ h.circuit C (sub c), ?_, (overlap_mono _ Set.Subset.rfl incl).trans h.price⟩
  intro C c
  have le : ⋃₀ (Q \ {C}) ⊆ ⋃₀ (P \ {C}) :=
    Set.sUnion_mono (fun _ m ↦ ⟨sub m.1,m.2⟩)
  exact Nat.eq_zero_of_le_zero ((overlap_mono _ Set.Subset.rfl le).trans_eq (h.skew C (sub c)))

theorem levelBlocks : LevelBlocks := by
  intro E _ U A P d h many
  let Z := {C : Set E | overlap U A C = 0}
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard P Z
  by_cases enough : d ≤ (P ∩ Z).ncard
  · obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq enough
    have inside := sub.trans Set.inter_subset_left
    exact ⟨Q,inside,card,h.subset inside,0,by decide,fun _ m ↦ (sub m).2⟩
  obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq (show d ≤ (P \ Z).ncard by omega)
  have inside := sub.trans Set.sdiff_subset
  refine ⟨Q,inside,card,h.subset inside,1,le_rfl,?_⟩
  intro C c
  have pos : overlap U A C ≠ 0 := (sub c).2
  have le := (overlap_mono U Set.Subset.rfl (Set.subset_sUnion_of_mem (inside c))).trans h.price
  omega

end GroupOptimization.GeneralDeltaIP.Grid
