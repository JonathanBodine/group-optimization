import GeneralDeltaChallenges.FarmExceptions

/-! # Restriction of site boxes and a short representation of the mark difference -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open Finset
variable {n k s g : ℕ} {F : Farm n s} {I : F.Boxes}

namespace Farm.Narrows

theorem accepts (hn : F.Narrows I g) {h x} (ha : (F.restrict I).accepts h x) :
    F.accepts h x :=
  fun i ↦ ⟨hn.inside i _ (ha i).1,(ha i).2⟩

theorem valid (_ : F.Narrows I g) (hv : F.Valid) : (F.restrict I).Valid := hv

theorem limits (hn : F.Narrows I g) {B : ℕ} (hl : F.Limits B) :
    (F.restrict I).Limits B :=
  fun h x ha ↦ hl h x (hn.accepts ha)

theorem packed (_ : F.Narrows I g) {q : ℕ} (hp : F.Packed q) : (F.restrict I).Packed q := hp

end Farm.Narrows

namespace Exc

variable {H : Type} [AddCommGroup H]

/-- The successive partial sums of a minimal representation are distinct and nonzero. -/
theorem short [Fintype H] (v : Fin s → H) :
    ∃ S : Finset (Fin s), S.card < Fintype.card H ∧ ∑ i ∈ S, v i = ∑ i, v i := by
  let A := univ.filter (fun S : Finset (Fin s) ↦ ∑ i ∈ S, v i = ∑ i, v i)
  obtain ⟨S,hs,least⟩ := exists_min_image A card
    (show A.Nonempty from ⟨univ,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have eq := (mem_filter.mp hs).2
  have diff (U V : Finset (Fin s)) (sub : U ⊂ V) (le : V ⊆ S) :
      ∑ i ∈ U, v i ≠ ∑ i ∈ V, v i := by
    intro same
    have ne : (V \ U).Nonempty := sdiff_nonempty.mpr sub.2
    have small : S \ (V \ U) ⊂ S := by
      refine ⟨sdiff_subset,fun rev ↦ ?_⟩
      obtain ⟨x,hx⟩ := ne
      exact (mem_sdiff.mp (rev (le (mem_sdiff.mp hx).1))).2 hx
    apply (card_lt_card small).not_ge
    apply least
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [sum_sdiff_eq_sub (sdiff_subset.trans le),sum_sdiff_eq_sub sub.1,same,sub_self,sub_zero,eq]⟩
  let P := fun i ↦ S.filter (· ≤ i)
  have inc {i j} (hj : j ∈ S) (lt : i < j) : P i ⊂ P j := by
    refine ⟨fun l hl ↦ ?_,fun rev ↦ lt.not_ge ?_⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hl).2.trans lt.le⟩
    exact (mem_filter.mp (rev (mem_filter.mpr ⟨hj,le_rfl⟩))).2
  let b := fun i ↦ ∑ j ∈ P i, v j
  have inj : Set.InjOn b S := by
    intro i hi j hj h
    rcases lt_trichotomy i j with l | e | l
    · exact (diff _ _ (inc hj l) (filter_subset _ _) h).elim
    · exact e
    · exact (diff _ _ (inc hi l) (filter_subset _ _) h.symm).elim
  have sub : S.image b ⊂ univ := by
    refine ⟨subset_univ _,fun rev ↦ ?_⟩
    obtain ⟨i,hi,zero⟩ := mem_image.mp (rev (mem_univ (0 : H)))
    have e : ∅ ⊂ P i := empty_ssubset.mpr ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
    exact diff _ _ e (filter_subset _ _) (by rw [sum_empty]; exact zero.symm)
  exact ⟨S,by simpa only [card_image_of_injOn inj, card_univ] using card_lt_card sub,eq⟩

end Exc
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
