import GeneralDeltaChallenges.Paper6ArityDense

/-! # Returning from signed coordinates to the original dense matrix -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Matrix Function Polyhedra Binary PortMinor
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Dense
variable {t p q : ℕ}

theorem distinct (s : Fin t → Bool) : Injective (site ∘ flag s) := by
  intro a b
  cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp [site,flag]

theorem coordinate (s : Fin t → Bool) (a : Site t) (j : Fin t) :
    (sign (flag s a) j : ℚ) = Stable.Box.act (s j) (Local.unit a j) := by
  cases a using Fin.lastCases with
  | last => simp [flag,sign,Stable.Box.act,Local.unit,Fin.castSucc_ne_last]
  | cast i =>
    by_cases h : j = i
    · subst i
      cases hs : s j <;> simp [flag,sign,Gain.Reading.unit,Local.unit,Stable.Box.act,hs]
    simp [flag,sign,Gain.Reading.unit,Local.unit,Stable.Box.act,h]

theorem raw_mul (D : Dense p t q) (x : Fin q → ℚ) (j : Fin t) :
    (rat D.raw.P *ᵥ x) j = Stable.Box.act (D.positive j) ((rat D.P *ᵥ x) j) := by
  cases hs : D.positive j <;>
    simp [mulVec_apply,dotProduct,raw,hs,Stable.Box.act,Finset.sum_neg_distrib]

theorem ready (D : Dense p t q) (h : D.Coherent)
    (f : LinearIndependent ℚ (rat D.M).row) : D.raw.Ready := by
  refine ⟨h.tu,f,?_⟩
  intro x ax hx
  obtain ⟨a,b,eq⟩ := h.images x ax hx
  refine ⟨a,b,?_⟩
  change rat D.raw.P *ᵥ x = Local.root a b
  funext j
  rw [raw_mul,eq]
  simp only [link,Pi.sub_apply,Int.cast_sub,coordinate,Local.root]
  cases hs : D.positive j <;> simp [Stable.Box.act,sub_eq_add_neg,add_comm]

variable {I Y : Type} {h n : I → ℕ} (A : ∀ i, Dense (h i) t (n i))
    (F : Y → Flag t × Flag t)

theorem readings (i : I) : (panel A F).readings i = rat (A i).P := by
  ext j e
  rw [Panel.readings,Matrix.mul_apply,Finset.sum_eq_single j]
  · cases hs : (A i).positive j <;>
      simp [Panel.basis,link,sign,panel,flag,Gain.Reading.unit,Stable.Box.act,raw,hs]
  · intro k _ ne
    simp [Panel.basis,panel,link,flag,sign,Gain.Reading.unit,Ne.symm ne]
  simp

theorem original : (panel A F).matrix = matrix A F := by
  unfold Panel.matrix matrix
  simp_rw [readings]
  rfl

end Dense

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
