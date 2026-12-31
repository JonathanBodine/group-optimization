import GeneralDeltaChallenges.TrackHeights

/-! # Separating heights by offsets in increasing order -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

theorem offset : Offset := by
  intro R _ v d
  let idx (i : R) := ((Fintype.equivFin R) i).val
  let before (i j : R) := v i < v j ∨ (v i = v j ∧ idx i < idx j)
  let pred (i : R) := {j | before j i}
  let t (i : R) := 1 + (pred i).ncard * d
  have step (i j) (h : before i j) : v i + t i + d ≤ v j + t j := by
    have sub : pred i ⊂ pred j := by
      constructor
      · intro k hk
        change before k j
        change before k i at hk
        unfold before at *
        omega
      intro le
      have loop : before i i := le h
      simp [before] at loop
    have gap := Nat.mul_le_mul_right d (show (pred i).ncard + 1 ≤ (pred j).ncard from
      Set.ncard_lt_ncard sub)
    rw [Nat.succ_mul] at gap
    unfold t before at *
    omega
  refine ⟨t,?_,?_⟩
  · intro i
    have bound : (pred i).ncard ≤ Fintype.card R := by
      rw [← Nat.card_eq_fintype_card]
      exact Set.ncard_le_card _
    exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (Nat.mul_le_mul_right d bound) _⟩
  intro i j ne
  have diff : idx i ≠ idx j := fun h ↦ ne ((Fintype.equivFin R).injective (Fin.ext h))
  have cmp : before i j ∨ before j i := by unfold before; omega
  exact cmp.imp (step i j) (step j i)

end GroupOptimization.GeneralDeltaIP.Tracks
