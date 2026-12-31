import GeneralDeltaChallenges.ShrinkStock

/-! # Selecting blocks with a uniform bound on simultaneous costs -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

def CheapBlocks : Prop :=
  ∀ {m d k : ℕ} {b z : ℚ} (h : Fin m → ℚ), 0 < k → 2*tax d*k ≤ m →
    0 ≤ b → 0 ≤ z → (∀ i, 0 ≤ h i) → (∑ i, h i) ≤ (m:ℚ)*b + z →
    ∃ U : Finset (Fin m), k ≤ U.card ∧ ∀ X ⊆ U,
      (∑ i ∈ X, (tax d:ℚ)*(h i+b)) ≤ ((4*tax d*k:ℕ):ℚ)*b + z

end GroupOptimization.GeneralDeltaIP.PolyHit
