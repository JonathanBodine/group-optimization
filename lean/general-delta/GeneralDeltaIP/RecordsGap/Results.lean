import GeneralDeltaChallenges.RecordsGap

/-! # Counting corner labels and gaps touching a set of labels -/

namespace GroupOptimization.GeneralDeltaIP.Records

open SquareTest Function
open scoped Classical

theorem margins : Margins := by
  intro n h
  let code (i : Rim n) : Fin 4 × Bool × ℕ :=
    (side i, decide ((pos i).val < h),
      if (pos i).val < h then (pos i).val else n - (pos i).val)
  have small (i : ↥(corners n h)) : (code i.val).2.2 < h := by
    have bad : ¬safe h i.val := i.property
    unfold safe at bad
    simp only [code]
    split <;> omega
  let f : ↥(corners n h) → Fin 4 × Bool × Fin h :=
    fun i ↦ ((code i.val).1, (code i.val).2.1, ⟨_, small i⟩)
  have inj : Injective f := by
    intro i j eq
    have sideEq : side i.val = side j.val := congrArg (fun z : Fin 4 × Bool × Fin h ↦ z.1) eq
    have low : (pos i.val).val < h ↔ (pos j.val).val < h := by
      simpa [f, code] using congrArg (fun z ↦ z.2.1) eq
    have dist := congrArg (fun z ↦ z.2.2.val) eq
    simp only [f, code] at dist
    have posEq : pos i.val = pos j.val := by
      apply Fin.ext
      split_ifs at dist <;> omega
    exact Subtype.ext (finProdFinEquiv.symm.injective (Prod.ext sideEq posEq))
  have bound := Fintype.card_le_of_injective f inj
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [← Nat.mul_assoc] using bound

theorem meetings : Meetings := by
  intro n B
  have one (u : Bool) : ((fun g : Gap n ↦ tip g u) ⁻¹' B).ncard ≤ B.ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun g : Gap n ↦ tip g u) (fun _ h ↦ h)
    rintro ⟨i,j⟩ _ ⟨a,b⟩ _ eq
    cases u <;> simpa [tip, slot] using eq
  have eq : meeting B = ((fun g : Gap n ↦ tip g false) ⁻¹' B) ∪
      ((fun g : Gap n ↦ tip g true) ⁻¹' B) := by
    ext g
    simp [meeting]
  rw [eq, two_mul]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (one false) (one true))

theorem neighborsBound : Neighbors := by
  intro n g
  have card : (Set.range (tip g)).ncard ≤ 2 := by
    rw [← Set.image_univ]
    refine le_trans (Set.ncard_image_le (s := Set.univ) (f := tip g)) ?_
    simp
  exact (meetings (Set.range (tip g))).trans (by omega)

end GroupOptimization.GeneralDeltaIP.Records
