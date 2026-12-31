import GeneralDeltaIP.Minimum.Basic
import GeneralDeltaIP.Descent.Basic
import GeneralDeltaIP.Test.Basic
import GeneralDeltaIP.One.Reduction

/-! # Exact low cuts of minimum obstructions

The threshold excludes descent on both projections or both sections.
The surviving full-cap shore has exact reductions by the tight product
inequalities. Equality of orders then gives exactness on the opposite shore.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Minimum

open Binary Cap Saturation

variable {D A w j : ℕ} {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)}

private theorem order_eq_of_full (X : Set ι) [Fintype X] [Fintype ↥(Xᶜ : Set ι)]
    (hp : rho (project L X) = rho L) (hs : rho (sectionSpace L X) = rho L) :
    cutOrder (modTwo L) X = cutOrder L X := by
  have h := cutOrder_add_finrank_sectionSpace (modTwo L) X
  rw [(project_of_rho_eq L X hp).1, ← (sectionSpace_of_rho_eq L X hs).1,
    finrank_modTwo, finrank_modTwo] at h
  exact Nat.add_right_cancel (h.trans (cutOrder_add_finrank_sectionSpace L X).symm)

/-- Excluding simultaneous descent needs only a large distance and the
bound for smaller caps. No bound on the number of labels is used here. -/
theorem cut_of_large_distance
    (hD : 2 ≤ D) (hA : ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)),
      rho M < D → d₂ M ≤ A)
    (he : rho L = D) (X : Set ι) [Fintype X] [Fintype ↥(Xᶜ : Set ι)]
    (hlarge : 2 * A + cutOrder L X < d₂ L) : Cut D L X := by
  classical
  have hc :
      (rho (project L X) = D ∧ rho (sectionSpace L X) = D ∧
        rho (project L Xᶜ) = 1 ∧ rho (sectionSpace L Xᶜ) = 1) ∨
      (rho (project L Xᶜ) = D ∧ rho (sectionSpace L Xᶜ) = D ∧
        rho (project L X) = 1 ∧ rho (sectionSpace L X) = 1) := by
    have hd := descent_alternative L X (by omega)
    rw [he] at hd
    rcases hd with ⟨hp, hq⟩ | ⟨hs, ht⟩ | h
    · have := hA _ hp
      have := hA _ hq
      have := d₂_le_project_add_cutOrder L X
      omega
    · have := hA _ hs
      have := hA _ ht
      have := d₂_le_sectionSpace_add_cutOrder L X
      omega
    · exact h
  have ho : cutOrder (modTwo L) X = cutOrder L X := by
    rcases hc with ⟨hp, hs, _⟩ | ⟨hp, hs, _⟩
    · exact order_eq_of_full X (hp.trans he.symm) (hs.trans he.symm)
    · simpa only [cutOrder_compl] using
        order_eq_of_full Xᶜ (hp.trans he.symm) (hs.trans he.symm)
  obtain ⟨hs, hp⟩ := One.exact_of_order_eq L X ho
  obtain ⟨ht, hq⟩ := One.exact_of_order_eq L Xᶜ (by simpa only [cutOrder_compl] using ho)
  refine ⟨ho, hp, hs, hq, ht, ?_⟩
  rw [hp, hs, hq, ht]
  rcases hc with ⟨p, s, q, t⟩ | ⟨q, t, p, s⟩
  · exact .inl ⟨p, s, q, t, regular_modTwo_of_atMost_one (rho_le_iff.mp q.le),
      regular_modTwo_of_atMost_one (rho_le_iff.mp t.le)⟩
  · exact .inr ⟨q, t, p, s, regular_modTwo_of_atMost_one (rho_le_iff.mp p.le),
      regular_modTwo_of_atMost_one (rho_le_iff.mp s.le)⟩

/-- The same threshold works simultaneously for every cut of width at
most `w`. It allows for both projection rank losses before proving exactness. -/
theorem Minimal.low_cuts (hm : Minimal D j L)
    (hD : 2 ≤ D) (hA : ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)),
      rho M < D → d₂ M ≤ A)
    (hj : 2 * (2 * A + w + 2 * Nat.log 2 D) < j) :
    rho L = D ∧ ∀ (X : Set ι) [Fintype X] [Fintype ↥(Xᶜ : Set ι)],
      cutOrder (modTwo L) X ≤ w → Cut D L X := by
  have hc : j ≤ 2 * d₂ L := hm.2.1.trans (regularCost_le_twice_regularDistance _)
  have he : rho L = D := by
    rcases hm.1.eq_or_lt with he | hl
    · exact he
    · have := hA _ hl
      omega
  refine ⟨he, ?_⟩
  intro X _ _ hx
  have ho := LowCut.order_le (show LowCut w L X from .inr hx) hm.1
  exact cut_of_large_distance hD hA he X (by omega)

theorem obstructions : Obstructions := by
  intro h
  obtain ⟨D, A, hD, hb, hprev, hA⟩ := least_unbounded h
  refine ⟨D, A, hD, hb, hprev, hA, exists_minimal hb, ?_⟩
  intro w j ι _ L hm hj
  exact hm.low_cuts hD hA hj

end GroupOptimization.GeneralDeltaIP.Minimum
