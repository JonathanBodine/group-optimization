import GeneralDeltaIP.HighLabels.Pools

/-!
# Linear labels from a shifted starting point

Use a common displacement K annihilating the label group. First take
K steps backwards on each axis from zero. Starting there, the two
pools in a new motion supply K+i and K+j forward steps, with labels
independent of the requested coefficients.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}
variable [Fintype G] {t s : Transfer} {m K J : ℕ}

theorem start (basis : RootBasis t s) (neg : A.Can (-(m : ℤ) • (t + s)))
    (size : Fintype.card G * K ≤ m) (kill : ∀ a : G, (K : ℤ) • a = 0) :
    ∃ x, A.Lift x ∧ x ∘ A.σ = -(K : ℤ) • (t + s) ∧ A.label x = 0 := by
  obtain ⟨u, hu, tu⟩ := neg
  have zero : A.Lift 0 := ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩
  have trace : (0 : Fin A.n → ℤ) ∘ A.σ - u ∘ A.σ = (m : ℤ) • (t + s) := by
    rw [tu, neg_smul]
    change 0 - _ = _
    rw [zero_sub, neg_neg]
  obtain ⟨a, b, _, pool⟩ := rectangle (A := A) basis hu zero trace size
  obtain ⟨z, _, lift, tz, lz⟩ := pool K le_rfl K le_rfl
  refine ⟨0 - z, lift, ?_, ?_⟩
  · rw [zero_sub, neg_smul, smul_add, ← tz]
    rfl
  · rw [map_sub, map_zero, lz, kill, kill, add_zero, sub_zero]

theorem signed_labels (basis : RootBasis t s) (high : A.High m (t + s))
    (size : Fintype.card G * (K + J) ≤ m) (enough : J ≤ K)
    (kill : ∀ a : G, (K : ℤ) • a = 0) :
    ∃ a b : G, (s = 0 → b = 0) ∧ ∀ i j : ℤ, |i| ≤ J → |j| ≤ J →
      ∃ x, A.Lift x ∧ x ∘ A.σ = i • t + j • s ∧ A.label x = i • a + j • b := by
  obtain ⟨x, hx, tx, lx⟩ := start basis high.2
    ((Nat.mul_le_mul_left _ (Nat.le_add_right K J)).trans size) kill
  obtain ⟨y, hy, ty⟩ := high.1
  have trace : y ∘ A.σ - x ∘ A.σ = ((m + K : ℕ) : ℤ) • (t + s) := by
    rw [tx, ty, neg_smul, sub_neg_eq_add, Nat.cast_add, add_smul]
  obtain ⟨a, b, bz, pool⟩ := rectangle (A := A) basis hx hy trace
    (size.trans (Nat.le_add_right m K))
  refine ⟨a, b, bz, ?_⟩
  intro i j hi hj
  have shift (r : ℤ) (hr : |r| ≤ J) :
      (K + r : ℤ).toNat ≤ K + J ∧ ((K + r : ℤ).toNat : ℤ) = K + r := by
    have := abs_le.mp hr
    omega
  obtain ⟨z, lift, _, tz, lz⟩ := pool _ (shift i hi).1 _ (shift j hj).1
  rw [(shift i hi).2, (shift j hj).2, add_smul, add_smul] at tz lz
  refine ⟨x + z, lift, ?_, ?_⟩
  · change x ∘ A.σ + z ∘ A.σ = _
    rw [tx, tz, neg_smul, smul_add]
    abel
  · rw [map_add, lx, lz, kill, kill, zero_add, zero_add, zero_add]

end GroupOptimization.GeneralDeltaIP.Packing.HighMotion
