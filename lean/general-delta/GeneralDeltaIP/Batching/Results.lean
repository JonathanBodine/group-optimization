import GeneralDeltaIP.Batching.Blocks
import GeneralDeltaIP.Batching.Lots

/-! # Halving the total weight by a union of zero-sum blocks -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

theorem batching : Batching := by
  classical
  intro ι G _ _ s γ w B m hB hw hz K hdiv hm htotal
  obtain ⟨p, hd, hu, hb⟩ := zero_blocks s γ hz
  let weight (u : Finset ι) := ∑ i ∈ u, w i
  have hsub : ∀ u ∈ p, u ⊆ s := biUnion_subset.mp (show p.biUnion id ⊆ s from hu.le)
  have hbound : ∀ u ∈ p, 1 ≤ weight u ∧ weight u ≤ K := by
    intro u h
    obtain ⟨hne, hc, _⟩ := hb u h
    refine ⟨sum_pos (f := w) (fun i hi ↦ (hw i (hsub u h hi)).1) hne, ?_⟩
    calc
      weight u ≤ ∑ _i ∈ u, B := sum_le_sum (fun i hi ↦ (hw i (hsub u h hi)).2)
      _ = u.card * B := by rw [sum_const]; rfl
      _ ≤ K := Nat.mul_le_mul_right B hc
  have hsum : ∑ u ∈ p, weight u = ∑ i ∈ s, w i := by
    rw [← hu, sum_biUnion hd]
    rfl
  obtain ⟨q, hq, he⟩ := half_lots p weight (Nat.mul_pos Fintype.card_pos hB)
    hbound hdiv hm (by rwa [hsum])
  have hqd := hd.subset (coe_subset.mpr hq)
  refine ⟨q.biUnion id, biUnion_subset.mpr (fun u h ↦ hsub u (hq h)), ?_, ?_⟩
  · rw [sum_biUnion hqd]
    exact sum_eq_zero (fun u h ↦ (hb u (hq h)).2.2)
  · rw [sum_biUnion hqd, ← hsum]
    exact he

end GroupOptimization.GeneralDeltaIP.Gain
