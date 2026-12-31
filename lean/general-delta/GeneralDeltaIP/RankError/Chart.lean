import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.Saturation.Regular

/-! # Normalization at a prescribed binary coordinate basis

Surjectivity gives an odd normalized minor at the chosen coordinates.
The rational cap-one chart there is integral and totally unimodular.
Its identity minor certifies full binary rank.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Matrix Module Saturation Cap

theorem regular_chart {ι : Type} [Fintype ι] {r : ℕ} (J : Fin r → ι)
    {R : Submodule (ZMod 2) (ι → ZMod 2)} (hr : Binary.Regular R)
    (hb : Function.Bijective (fun x : R => x.val ∘ J)) :
    ∃ T : Matrix (Fin r) ι ℤ, T.IsTotallyUnimodular ∧
      T.submatrix id J = 1 ∧ Binary.rowSpace T = R := by
  obtain ⟨L, hl, rfl⟩ := hr.exists_lift
  let f := LinearMap.funLeft (ZMod 2) (ZMod 2) J
  have hd : finrank ℚ L = r := by
    have he := (LinearEquiv.ofBijective (f.comp (modTwo L).subtype) hb).finrank_eq
    simpa [finrank_pi] using he
  have hs : (modTwo L).map f = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x, hx⟩ := hb.2 y
    exact ⟨x.val, x.property, hx⟩
  have ex := exists_presentation L
  rw [hd] at ex
  obtain ⟨A, ha⟩ := ex
  have ho := (odd_normalized_iff_binary_basis ha J).mpr hs
  have hn : magnitude A J ≠ 0 := (normalized_ne_zero_iff A J).mp
    (fun h => ho (h.symm ▸ dvd_zero _))
  obtain ⟨M, hm, he, hrows⟩ := exists_rational_tu_chart ha hl hn
  obtain ⟨T, ht, rfl⟩ := integral_of_rational_tu hm
  have hi : T.submatrix id J = 1 := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    simpa [Matrix.one_apply] using congrArg (fun N => N i j) he
  have hc : ¬ 2 ∣ content T := by
    intro h
    have := h.trans (content_dvd T J)
    simp [magnitude, hi] at this
  refine ⟨T, ht, hi, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_modTwo.mpr ⟨T i, hrows i, rfl⟩
  · rw [Binary.rowSpace, finrank_span_eq_card (binary_independent_of_odd_content hc),
      Fintype.card_fin, finrank_modTwo, hd]

end GroupOptimization.GeneralDeltaIP.RankError
