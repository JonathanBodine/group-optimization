import GeneralDeltaChallenges.TableRegion

/-! # Counting exceptional sites in all color tests -/

namespace GroupOptimization.GeneralDeltaIP.TableRegion

open Function Finset
open scoped Classical

/-- A representative has at most one preimage of each color. -/
private theorem per_test {W C : Type} [Fintype W] [Fintype C] (ok : Set W)
    (near : W → W → Prop) (col : W → C) (j : C × C) (D : Set W)
    (coloring : Coloring near col) :
    (used ok col j ∩ (rep ok near col j ⁻¹' D)).ncard ≤ D.ncard * 2 := by
  let S := used ok col j ∩ (rep ok near col j ⁻¹' D)
  let colors : Set C := {j.1,j.2}
  have close (x : W) : near (rep ok near col j x) x := by
    unfold rep
    split
    next h => exact coloring.swap h.choose_spec.2.2
    exact coloring.self x
  let code (x : S) : D × colors := (⟨_,x.property.2⟩,⟨col x, x.property.1.2⟩)
  have inj : Injective code := by
    intro x y eq
    have same : rep ok near col j x = rep ok near col j y :=
      congrArg (fun z : D × colors ↦ z.1.val) eq
    exact Subtype.ext (coloring.unique (close x) (same.symm ▸ close y)
      (congrArg (fun z : D × colors ↦ z.2.val) eq))
  have le := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at le
  have two : colors.ncard ≤ 2 := by
    by_cases eq : j.1 = j.2
    · simp [colors,eq]
    exact (Set.ncard_pair eq).le
  exact le.trans (Nat.mul_le_mul_left _ two)

theorem fewSkipped : FewSkipped := by
  intro W C _ _ ok near col D k coloring bound
  let S := fun j ↦ used ok col j ∩ (rep ok near col j ⁻¹' D j)
  have small (j) : (S j).ncard ≤ 4*k := by
    have le := per_test ok near col j (D j) coloring
    have := bound j
    unfold S
    omega
  have total (T : Set (C × C)) : (⋃ j ∈ T, S j).ncard ≤ T.ncard * (4*k) := by
    induction T,Set.toFinite T using Set.Finite.induction_on with
    | empty => simp
    | @insert j T fresh _ ih =>
      rw [Set.biUnion_insert,Set.ncard_insert_of_notMem fresh,add_mul,one_mul,add_comm]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small j) ih)
  simpa [skipped,S] using total Set.univ

end GroupOptimization.GeneralDeltaIP.TableRegion
