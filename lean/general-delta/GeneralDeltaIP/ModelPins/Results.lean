import GeneralDeltaIP.ModelPins.Tests
import GeneralDeltaIP.PatchPins.Results

/-! # Pins for the full sheet model

Pull the regular pins back to the original columns and adjoin all
anchors of pinned literals. A nonnegative vector avoiding this union
has a core component avoiding the regular pins. Every literal with a
positive coefficient then has zero value by the sheet transversal.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

private theorem term_zero {N r : ℕ} {a : Fin r → ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    {z : Fin N → ℤ} (zero : a ⬝ᵥ (W *ᵥ z) = 0) :
    realGain a ⬝ᵥ (realMatrix W *ᵥ realGain z) = 0 := by
  have cast : realMatrix W *ᵥ realGain z = realGain (W *ᵥ z) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec W z j).symm
  rw [cast]
  simpa [realGain, dotProduct] using congrArg (Int.cast (R := ℝ)) zero

theorem modelPins : ModelPins := by
  classical
  intro r d l H M hd hm
  have : NeZero M := ⟨hm.ne'⟩
  obtain ⟨c, core⟩ := tuAnnihilation r d M hd hm
  obtain ⟨k, sheet⟩ := patchPins l (Fintype.card (Fin r → ZMod M))
  refine ⟨c + k*H, ?_⟩
  intro N h T W frame F D a test
  let _ := D.finite
  obtain ⟨Y, size, ann⟩ := core _ _ D.regular (frame.restricted_cap D.core)
    a (ModelPins.core D test)
  obtain ⟨P, bound, vanish⟩ := sheet (G := Fin r → ZMod M) le_rfl D.chart _ _ D.good D.ref
    (fun v j ↦ ((W *ᵥ D.term v) j : ZMod M)) (fun v ↦ a ⬝ᵥ (W *ᵥ D.term v))
    (ModelPins.sheet D test)
  let f := D.core.orderEmbOfFin rfl
  let S := Y.image f ∪ P.biUnion D.anchor
  refine ⟨S, ?_, ?_⟩
  · have count := card_biUnion_le_card_mul P D.anchor H (fun v _ ↦ D.size v)
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans size)
      (count.trans (Nat.mul_le_mul_right _ bound)))
  intro x hx
  have off (i) (hi : i ∈ S) : x i = 0 := hx.1 i (fun e ↦ (mem_sdiff.mp e).2 hi)
  have full : Cone T F x :=
    ⟨fun i hi ↦ hx.1 i (fun e ↦ hi (mem_sdiff.mp e).1), hx.2⟩
  obtain ⟨u, p, hu, le, eq, nn, pos, anchor, _⟩ := D.read x full
  have top : realGain a ⬝ᵥ (realMatrix W *ᵥ u) = 0 := by
    rw [← restrict_real W hu.1]
    refine ann (u ∘ f) ⟨?_, fun _ ↦ hu.2.1 _, (restrict_real T hu.1).trans hu.2.2⟩
    intro j hj
    have mem : j ∈ Y := by simpa using hj
    exact le_antisymm ((le _).trans_eq (off _ (mem_union_left _ (mem_image_of_mem f mem))))
      (hu.2.1 _)
  have kill := vanish p pos (fun v hv ↦ anchor v (fun i hi ↦
    off i (mem_union_right _ (mem_biUnion.mpr ⟨v, hv, hi⟩))))
  rw [eq, mulVec_add, dotProduct_add, top, zero_add, mulVec_sum, dotProduct_sum]
  refine sum_eq_zero fun v _ ↦ ?_
  rw [mulVec_smul, dotProduct_smul]
  rcases (nn v).eq_or_lt with hp | hp
  · rw [← hp, zero_smul]
  rw [term_zero (kill v hp), smul_zero]

end GroupOptimization.GeneralDeltaIP.Gain
