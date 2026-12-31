import GeneralDeltaChallenges.StripUnique
import GeneralDeltaIP.WingCost.Basic

/-! # Unique pins are preserved after projecting to the tested coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Strip

open Relations Binary Wing
open scoped Classical

private theorem read_response {I : Type} (U : Space I) {S B : Set I} (sub : S ⊆ B)
    (D : Set ↥B) (x : Bits ↥S) :
    x ∈ response U (Subtype.val '' D) S ↔
      (fun i : ↥(Subtype.val ⁻¹' S : Set ↥B) ↦ x ⟨i.val.val, i.property⟩) ∈
        response (project U B) D (Subtype.val ⁻¹' S) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨mem, pin⟩ := mem_center_iff.mp hy
    exact ⟨restrictCoords (ZMod 2) B y,
      mem_center_iff.mpr ⟨⟨y, mem, rfl⟩, fun i hi ↦ pin _ ⟨i, hi, rfl⟩⟩, rfl⟩
  rintro ⟨y, hy, eq⟩
  obtain ⟨⟨z, hz, rfl⟩, pin⟩ := mem_center_iff.mp hy
  refine ⟨z, mem_center_iff.mpr ⟨hz, ?_⟩, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact pin i hi
  funext i
  exact congrFun eq ⟨⟨i.val, sub i.property⟩, i.property⟩

theorem restrictUnique : RestrictUnique := by
  intro I U S R C dis unique T
  refine ⟨fun i hi ↦ Set.disjoint_right.mp dis (unique.1 hi), ?_⟩
  intro D sub same
  have inc : Subtype.val '' D ⊆ R := by
    rintro _ ⟨i, hi, rfl⟩
    exact i.property.resolve_left (sub hi)
  have image : Subtype.val '' (Subtype.val ⁻¹' C : Set ↥(S ∪ R)) = C := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, hi, rfl⟩
      exact hi
    exact fun i hi ↦ ⟨⟨i, .inr (unique.1 hi)⟩, hi, rfl⟩
  have eq : Subtype.val '' D = C := by
    apply unique.2 _ inc
    ext x
    have right := read_response U Set.subset_union_left
      (Subtype.val ⁻¹' C : Set ↥(S ∪ R)) x
    rw [image] at right
    rw [read_response U Set.subset_union_left D x, same, ← right]
  rw [← eq, Set.preimage_image_eq _ Subtype.val_injective]

theorem interiorWidth_of_small (small : SmallBorder) : InteriorWidth := by
  intro width h
  obtain ⟨w, bound⟩ := small width h
  refine ⟨w, ?_⟩
  intro I _ U S R C size dis unique
  apply bound _ _ _ _ (restrictUnique U S R C dis unique)
  exact le_trans (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hi ↦ hi)
    Subtype.val_injective.injOn) size

end GroupOptimization.GeneralDeltaIP.Strip
