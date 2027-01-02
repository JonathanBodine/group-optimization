import GroupOptimization.DeltaModularIP.Shared.Binary.WidthBalanced
import GroupOptimization.DeltaModularIP.Shared.Grid.Dual

/-! # Grid size is bounded by both layout widths -/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary

variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]
  {U : Submodule K (ι → K)} {V : Submodule K (κ → K)}

theorem HasMinor.linearWidth_le (h : HasMinor U V) : linearWidth V ≤ linearWidth U := by
  obtain ⟨η,W,hw,e,rfl⟩ := h
  let := Fintype.ofEquiv _ e
  rw [linearWidth_equiv]
  exact hw.linearWidth_le

theorem HasMinor.branchWidth_le (h : HasMinor U V) : branchWidth V ≤ branchWidth U := by
  obtain ⟨η,W,hw,e,rfl⟩ := h
  let := Fintype.ofEquiv _ e
  rw [branchWidth_equiv]
  exact branchWidth_minor_le hw

namespace Grid

theorem linear_lower (n : ℕ) : n ≤ 4 * linearWidth (gradient n) := by
  obtain ⟨S,hs,hw⟩ := linearWidth_bisect (gradient n) (n*(n+1)) (by rw [card_edges]; omega)
  obtain ⟨hr,hc⟩ := mixedLines n S
  have := bisection n _ S hs hr hc
  omega

theorem branch_lower (n : ℕ) : n ≤ 6 * branchWidth (gradient n) := by
  by_cases hn : n = 0
  · omega
  have he : 2 ≤ Nat.card (Edge n) := by
    rw [card_edges]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.succ_pos n))
  obtain ⟨S,hw,hs⟩ := balanced_cut (gradient n) he
  obtain ⟨hr,hc⟩ := mixedLines n S
  have hm := small_side S _ hr hc
  rw [card_edges] at hs
  have hl : n * (n+1) ≤ 6 * branchWidth (gradient n) * (n+1) := by
    have h := Nat.mul_le_mul_right (n+1) hw
    nlinarith
  exact Nat.le_of_mul_le_mul_right hl (Nat.succ_pos n)

theorem lowerBounds :
    open Cap Saturation Triangular in
    ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (n : ℕ),
      HasMinor U (gradient n) → n ≤ 4 * linearWidth U ∧ n ≤ 6 * branchWidth U := by
  intro ι _ U n h
  exact ⟨(linear_lower n).trans (Nat.mul_le_mul_left _ h.linearWidth_le),
    (branch_lower n).trans (Nat.mul_le_mul_left _ h.branchWidth_le)⟩

end Grid

end GroupOptimization.DeltaModularIP.Shared
