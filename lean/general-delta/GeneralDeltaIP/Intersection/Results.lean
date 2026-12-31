import GeneralDeltaIP.Intersection.Integral
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.Binary.Duality
import Mathlib.Data.Nat.Choose.Bounds

/-! # The binomial cap estimate and its fixed-distance version -/

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Module Submodule Saturation Binary Cap

theorem estimate : Estimate := by
  intro ι inst X Y a b
  let z := Module.finBasis ℤ (integralPoints (X ⊓ Y))
  obtain ⟨p,hp,x,hx⟩ := extend inf_le_left z
  obtain ⟨q,hq,y,hy⟩ := extend inf_le_right z
  rw [finrank_integralPoints] at hp hq
  have hs := finrank_sup_add_finrank_inf_eq X Y
  have h := bound_of_bases z x y hx hy
  simp only [Fintype.card_fin] at h
  rw [show a = q by unfold a; omega, show b = p by unfold b; omega,
    Nat.choose_symm_add, Nat.add_comm q p]
  exact h

theorem bound_of_distance {ι : Type} [Fintype ι] (X Y : Submodule ℚ (ι → ℚ))
    {k : ℕ} (hd : distance X Y ≤ k) :
    rho (X ⊓ Y) ≤ (2*k).choose k * rho X * rho Y := by
  have hs := finrank_sup_add_finrank_inf_eq X Y
  unfold distance at hd
  apply (estimate X Y).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact (Nat.choose_le_choose _ (show
    (finrank ℚ ↥(X ⊔ Y) - finrank ℚ X) + (finrank ℚ ↥(X ⊔ Y) - finrank ℚ Y) ≤ 2*k
    by omega)).trans (by
      have h := Nat.choose_le_middle (finrank ℚ ↥(X ⊔ Y) - finrank ℚ X) (2*k)
      rwa [show 2*k/2 = k by omega] at h)

theorem distanceBound : DistanceBound := by
  intro ι inst X Y k hd
  refine max_le (bound_of_distance X Y hd) ?_
  have hh := bound_of_distance (dual X) (dual Y) (k := k) (by rwa [distance_dual])
  rwa [← dual_sup,rho_dual,rho_dual,rho_dual] at hh

end GroupOptimization.GeneralDeltaIP.Intersection
