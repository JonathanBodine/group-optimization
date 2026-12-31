import GeneralDeltaIP.Packing.Sum

/-!
# Binary packing bounds

Combine strict descent on direct sums, monotonicity for binary minors and
the valuation bound for the original rational space. There is no need to
commute reduction with the minor operations.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Replication Saturation Triangular

variable {ι κ η : Type} [Fintype ι] {s D : ℕ} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {L : Submodule ℚ (ι → ℚ)} {V : Submodule (ZMod 2) (κ → ZMod 2)}

theorem NonregularSum.le_sigma (h : NonregularSum U s) : s ≤ sigma U := by
  rename_i g
  revert g
  induction h with
  | zero => intro; exact Nat.zero_le _
  | one hn =>
    intro
    exact Nat.pos_of_ne_zero (fun hz => hn (sigma_eq_zero_iff.mp hz))
  | @cons ι κ U V s hn _ ih =>
    intro g
    let := Fintype.ofInjective (Sum.inl : ι → ι ⊕ κ) Sum.inl_injective
    let := Fintype.ofInjective (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective
    have h := Nat.succ_le_of_lt (lt_of_le_of_lt ih (sigma_lt_directSum hn V))
    convert h using 2

theorem packingBound : PackingBound := by
  intro ι κ η _ U V e s hm hs
  have := hm.finite
  let := Fintype.ofFinite κ
  let := Fintype.ofEquiv κ e.symm
  exact ⟨hs.le_sigma.trans ((sigma_copies_le V e).trans (sigma_minor_le hm)), sigma_le_tau U⟩

theorem Minor.packing_le_log (hm : Minor (modTwo L) V) (hc : Cap.AtMost L D)
    {e : η ≃ κ} (hs : NonregularSum (copies V e) s) : s ≤ Nat.log 2 D := by
  obtain ⟨h, h'⟩ := packingBound _ _ e s hm hs
  exact h.trans (h'.trans (tau_modTwo_le_log hc))

theorem capThreePacking : CapThreePacking := by
  intro ι κ η θ _ L V e X Y hc hm he
  by_contra! h
  have hs : NonregularSum (copies V e) 2 := he.symm ▸ NonregularSum.cons h.1 (.one h.2)
  exact (by decide : ¬ 2 ≤ Nat.log 2 3) (hm.packing_le_log hc hs)

end GroupOptimization.GeneralDeltaIP
