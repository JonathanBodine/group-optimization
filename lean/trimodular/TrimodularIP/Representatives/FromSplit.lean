import TrimodularIP.Representatives.Exterior

/-! # Proposition 4.1 and its implication for Theorem 1.2 -/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

/-- The existence statement of Proposition 4.1. The exterior budget is
multiplied through by 30, and the input is the unit space itself. -/
def RepresentativeFromSplit : Prop :=
  ∀ {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {p : ℕ} {h : ι → ℤ}
    {x y z a b : ι → ℝ} {W : ℝ},
    UnitSpace V → (p = 2 ∨ p = 3) → (∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3) →
    x ∈ V → 0 ≤ x → SignedSplit V (realVec h) x y z a b →
    Covers V p h b 30 → exteriorCost b x y z ≤ 30 * W →
    ∃ k : ι → ℤ, (∀ v : ι → ℤ, realVec v ∈ V → k ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
      cost (realVec k) x ≤ 1170 * W

/-- Theorem 1.2, existence, relative to Proposition 4.1. The same LP
applies when the total price is zero. -/
theorem congruenceRepresentative (hs : RepresentativeFromSplit)
    {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {p : ℕ} {h : ι → ℤ}
    {x c : ι → ℝ} (hv : UnitSpace V) (hp : p = 2 ∨ p = 3)
    (hb : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3) (hx : x ∈ V) (hn : 0 ≤ x)
    (hc : 0 ≤ c) (hcover : Covers V p h c 1) :
    ∃ k : ι → ℤ, (∀ v : ι → ℤ, realVec v ∈ V → k ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
      cost (realVec k) x ≤ 1170 * (c ⬝ᵥ x) := by
  obtain ⟨y, z, a, b, hsplit, hprice, hbudget⟩ := signedSplitLP V (realVec h) c x hx hn hc
  refine hs hv hp hb hx hn hsplit ?_ hbudget
  intro q hq hpos hch
  have hpos' : 0 ≤ realVec q := fun i ↦ by simpa using hpos i
  exact le_trans (by linarith [hcover q hq hpos hch]) (hprice _ hq.elementary.mem hpos')

end GroupOptimization.TrimodularIP.Representatives
