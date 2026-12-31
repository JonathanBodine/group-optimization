import GeneralDeltaChallenges.GridPrepare
import GeneralDeltaIP.GridPass.Basic
import GeneralDeltaIP.GridShorten.Results

/-! # Lifting collections of contracted strands to their original labels -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Block
open scoped Classical

theorem collect_lift (laws : ClearLaws) {E : Type} [Fintype E] {U : Space E}
    {X Y J D : Set E} {P : Set (Set E)} {b d : ℕ}
    (p : Pieces P) (sub : J ⊆ ⋃₀ P) (off : Disjoint D (⋃₀ P))
    (h : Collectible (cleared U J D) X Y (shorten P J) b d) :
    Collectible U X Y P b d := by
  obtain ⟨Q,short,size,link⟩ := h
  let R := {C ∈ P | ¬ C ⊆ J ∧ C \ J ∈ Q}
  have rp : R ⊆ P := fun _ c ↦ c.1
  have image : (fun C ↦ C \ J) '' R = Q := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨C,c,rfl⟩
      exact c.2.2
    intro S s
    obtain ⟨C,⟨c,live⟩,rfl⟩ := short s
    exact ⟨C,⟨c,live,s⟩,rfl⟩
  have inj := (p.shorten_inj J).mono
    (show R ⊆ {C ∈ P | ¬ C ⊆ J} from fun _ c ↦ ⟨c.1,c.2.1⟩)
  refine ⟨R,rp,by rw [← inj.ncard_image,image,size],?_⟩
  have labels : ⋃₀ Q ⊆ (⋃₀ P) \ J := (Set.sUnion_mono short).trans
    (sUnion_shorten P J).subset
  have safe := off.mono_right (Set.union_subset sub (labels.trans Set.sdiff_subset))
  have avoid : Disjoint (⋃₀ Q) (J ∪ D) := by
    refine Set.disjoint_union_right.mpr ⟨Set.disjoint_left.mpr fun _ hi ↦ (labels hi).2,?_⟩
    exact safe.symm.mono_left Set.subset_union_right
  have pins : ⋃₀ R ⊆ J ∪ ⋃₀ Q := by
    rintro i ⟨C,c,ic⟩
    by_cases hit : i ∈ J
    · exact .inl hit
    exact .inr ⟨C \ J,c.2.2,ic,hit⟩
  rw [cleared,(laws _ _ _).1 avoid,← center_union] at link
  exact (outward _ _ _ _ _ link).fewer pins

theorem collect_full (laws : ClearLaws) {E : Type} [Fintype E] {U : Space E}
    {X Y J D : Set E} {P : Set (Set E)} {b d t : ℕ} (bt : b ≤ t)
    (h : Connects (cleared U J D) X Y t) (many : d ≤ {C ∈ P | C ⊆ J}.ncard) :
    Collectible U X Y P b d := by
  obtain ⟨Q,sub,size⟩ := Set.exists_subset_card_eq many
  refine ⟨Q,fun _ c ↦ (sub c).1,size,?_⟩
  have pins : ⋃₀ Q ⊆ J := by
    rintro i ⟨C,c,ic⟩
    exact (sub c).2 ic
  have link : Connects (free (center U J) D) X Y b := fun A xa dis ↦
    (bt.trans (h A xa dis)).trans_eq ((laws U J D).2.1 A)
  exact (outward _ _ _ _ _ link).fewer pins

end GroupOptimization.GeneralDeltaIP.Grid
