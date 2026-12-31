import GeneralDeltaIP.HighLabels.Shift
import GeneralDeltaIP.HighLabels.Value

/-!
# Linear labels and values for high motions

Use the budget J+1 so the signed square always includes unit traces.
The initial shift is a multiple of the group order, and the diagonal
length is fixed before the group and the arm are specified.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

theorem highLabels : HighLabels := by
  intro g J hg
  let m := g * ((J+1)*g + (J+1))
  have enough : J+1 ≤ (J+1)*g := Nat.le_mul_of_pos_right _ hg
  have bound : (J+1)*g + (J+1) ≤ m := Nat.le_mul_of_pos_left _ hg
  refine ⟨m, by omega, ?_⟩
  intro G _ _ card A t s quiet basis high
  let K := (J+1) * Fintype.card G
  have size : Fintype.card G * (K + (J+1)) ≤ m :=
    Nat.mul_le_mul card (Nat.add_le_add_right (Nat.mul_le_mul_left _ card) _)
  have kill (a : G) : (K : ℤ) • a = 0 := by
    unfold K
    rw [Nat.cast_smul_eq_nsmul, mul_smul, card_nsmul_eq_zero, smul_zero]
  obtain ⟨a, b, bz, labels⟩ := HighMotion.signed_labels basis high size
    (Nat.le_mul_of_pos_right _ Fintype.card_pos) kill
  have can (i j : ℤ) (hi : |i| ≤ ((J + 1 : ℕ) : ℤ)) (hj : |j| ≤ ((J + 1 : ℕ) : ℤ)) :
      A.Can (i • t + j • s) := by
    obtain ⟨x, lift, trace, _⟩ := labels i j hi hj
    exact ⟨x, lift, trace⟩
  have zero : |(0 : ℤ)| ≤ ((J + 1 : ℕ) : ℤ) := by rw [abs_zero]; exact Nat.cast_nonneg _
  have one : |(1 : ℤ)| ≤ ((J + 1 : ℕ) : ℤ) := by simp
  have neg : |(-1 : ℤ)| ≤ ((J + 1 : ℕ) : ℤ) := by simp
  have tp : A.Can t := by simpa using can 1 0 one zero
  have tn : A.Can (-t) := by simpa using can (-1) 0 neg zero
  have sp : A.Can s := by simpa using can 0 1 zero one
  have sn : A.Can (-s) := by simpa using can 0 (-1) zero neg
  obtain ⟨v, w, wz, val⟩ := HighMotion.forced quiet tp tn sp sn
  refine ⟨a, b, v, w, fun z ↦ ⟨bz z, wz z⟩, ?_⟩
  intro i j hi hj
  obtain ⟨x, lift, trace, label⟩ := labels i j (by omega) (by omega)
  exact ⟨x, lift, trace, label, val i j x lift.positive trace⟩

end GroupOptimization.GeneralDeltaIP.Packing
