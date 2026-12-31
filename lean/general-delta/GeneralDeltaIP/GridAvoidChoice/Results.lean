import GeneralDeltaIP.GridAvoidChoice.Count

/-! # Choosing a set avoiding forbidden extensions

Treat repetitions as additional forbidden entries. The successful
tuple is then injective, and omitting an entry removes exactly one
element from its range.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Choice

theorem avoidChoice : AvoidChoice := by
  intro T _ P B m d bound large
  cases m with
  | zero => exact ⟨∅,Set.empty_subset _,Set.ncard_empty _,fun _ h ↦ h.elim⟩
  | succ n =>
    let bad (y : Fin n → P) := values y ∪ B (values y)
    have small (y : Fin n → P) : (bad y).ncard ≤ n+1+d := by
      have sub : values y ⊆ P := Set.range_subset_iff.mpr fun i ↦ (y i).property
      have size := (Choice.count y).trans (Nat.le_succ _)
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add size (bound _ sub size))
    obtain ⟨x,good⟩ := Choice.avoid bad small large
    have fresh (i) : (x i).val ∉ values (x ∘ i.succAbove) :=
      fun hit ↦ good i (.inl hit)
    have inj : Function.Injective (fun i ↦ (x i).val) := by
      intro i j eq
      by_contra ne
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm ne)
      exact fresh i ⟨k,eq.symm⟩
    refine ⟨values x,Set.range_subset_iff.mpr fun i ↦ (x i).property,?_,?_⟩
    · rw [values,Set.ncard_range_of_injective inj,Nat.card_fin]
    rintro _ ⟨i,rfl⟩
    have eq : values x \ {(x i).val} = values (x ∘ i.succAbove) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨j,rfl⟩,out⟩
        have ne : j ≠ i := fun same ↦ out (by rw [same]; exact rfl)
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
        exact ⟨k,rfl⟩
      rintro _ ⟨k,rfl⟩
      exact ⟨⟨i.succAbove k,rfl⟩,fun same ↦ i.succAbove_ne k (inj same)⟩
    rw [eq]
    exact fun hit ↦ good i (.inr hit)

end GroupOptimization.GeneralDeltaIP.Grid
