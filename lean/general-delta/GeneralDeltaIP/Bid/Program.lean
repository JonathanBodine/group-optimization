import GeneralDeltaChallenges.Bid

/-! # Feasibility and boundedness of the price program -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset Matrix
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
    {w c : V → ℤ} {W : ℤ} {P : Finset V} {S : Fin m → Finset V}

private theorem upperQ (x : Col V → ℚ) (i : V) :
    ((model w W P c S).A.map (Int.castRingHom ℚ) *ᵥ x) (.inl i) = x (.inl i) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, apply_ite]

private theorem lowerQ (x : Col V → ℚ) (i : V) :
    ((model w W P c S).A.map (Int.castRingHom ℚ) *ᵥ x) (.inr (.inl i)) = -x (.inl i) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, apply_ite]

private theorem heightQ (x : Col V → ℚ) (j : Fin m) :
    ((model w W P c S).A.map (Int.castRingHom ℚ) *ᵥ x) (.inr (.inr j)) =
      (∑ i ∈ S j, x (.inl i)) - x (.inr ()) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, apply_ite,
    sub_eq_add_neg]

theorem priceProgram : PriceProgram := by
  intro V _ _ m w W P c S nn pos
  have widths (i : V) : 0 ≤ (width P W i : ℚ) := by
    unfold width
    split <;> simp [nn]
  let vals := univ.image (fun j ↦ ∑ i ∈ S j, w i)
  have ne : vals.Nonempty := ⟨_, mem_image.mpr ⟨⟨0, pos⟩, mem_univ _, rfl⟩⟩
  let x : Col V → ℚ := Sum.elim 0 (fun _ ↦ vals.max' ne)
  refine ⟨⟨⟨x, ?_⟩, ?_⟩, ?_⟩
  · rintro (i | i | j)
    · rw [upperQ]
      exact widths i
    · rw [lowerQ]
      simpa only [model, x, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_zero] using widths i
    · rw [heightQ]
      have le : (∑ i ∈ S j, w i) ≤ vals.max' ne :=
        le_max' vals _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
      simpa [model, x] using (Int.cast_le (R := ℚ)).mpr le
  · intro d hd
    have zero (i : V) : d (.inl i) = 0 := by
      have up := hd (.inl i)
      have lo := hd (.inr (.inl i))
      rw [upperQ, Pi.zero_apply] at up
      rw [lowerQ, Pi.zero_apply] at lo
      exact le_antisymm up (neg_nonpos.mp lo)
    have last := hd (.inr (.inr ⟨0, pos⟩))
    rw [heightQ, Pi.zero_apply] at last
    simp only [zero, sum_const_zero, zero_sub, neg_nonpos] at last
    simp [model, dotProduct, Fintype.sum_sum_type, zero]
    linarith
  · rintro (i | i | j) (k | k) <;> simp only [model, of_apply, entries] <;>
      first | decide | split <;> decide

end GroupOptimization.GeneralDeltaIP.Stable.Bid
