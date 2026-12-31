import GeneralDeltaIP.GridCellDensity.Readings
import GeneralDeltaIP.GridTableDensity.Results

/-! # Counting circuits with too many cells -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Function
open scoped Classical

theorem cellDensity : CellDensity := by
  intro n a sparse E _ U P I M excluded dir desc
  let Q := {C ∈ P | a < (patternsAt M I C).ncard}
  have sub : Q ⊆ P := fun _ c ↦ c.1
  have off : Disjoint (⋃₀ P) I := Set.disjoint_left.mpr fun _ hp hi ↦ (desc _ hi).1 hp
  let W := center (dual U) ((⋃₀ P) ∪ I)ᶜ
  have exc : OmitBoth n W := (paddedExclusion n _ _ excluded.dual).1
  obtain ⟨f,inside,separate⟩ := Cells.labels (a := a) dir desc sub (fun _ c ↦ c.2)
  have inj : Injective f := fun i j eq ↦ separate i j fun x _ ↦ congrArg x eq
  have size : (Set.range f).ncard = Q.ncard * (a + 1) := by
    rw [← Set.image_univ,Set.ncard_image_of_injective _ inj,Set.ncard_univ,
      Nat.card_prod,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_fin]
  have inc : Set.range f ⊆ (⋃₀ Q) ∪ I := by
    rintro _ ⟨i,rfl⟩
    exact .inl ⟨_,i.1.property,inside i⟩
  have rank := (Linking.mono W inc).trans (Cells.rank dir sub off)
  have live : ∀ e ∈ Set.range f, ∃ x ∈ W, x e ≠ 0 := by
    rintro _ ⟨i,rfl⟩
    have c := sub i.1.property
    obtain ⟨x,hx,hit⟩ := Cells.word (dir.circuit _ c).dependency
      (show i.1.val ⊆ (⋃₀ P) ∪ I from (Set.subset_sUnion_of_mem c).trans Set.subset_union_left)
    exact ⟨x,hx,(hit _).mpr (inside i)⟩
  have unique : ∀ e ∈ Set.range f, ∀ i ∈ Set.range f, (∀ x ∈ W, x e = x i) → e = i := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ same
    exact congrArg f (separate i j same)
  have bound := (labelDensity n a sparse W _ exc live unique).trans (Nat.mul_le_mul_left a rank)
  rw [size,Nat.mul_succ,mul_comm Q.ncard a,Nat.mul_add] at bound
  exact Nat.le_of_add_le_add_left bound

end GroupOptimization.GeneralDeltaIP.Grid
