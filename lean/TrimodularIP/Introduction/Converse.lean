import TrimodularIP.Representatives.Representative

/-! # The converse and the integrality gap following Theorem 1.2 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Circuits Sites

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {h a : ι → ℤ} {p : ℕ} {x : ι → ℝ}

/-- Every representative gives a nonnegative fractional cover at its exact cost. -/
theorem representativeCovers
    (ha : ∀ v : ι → ℤ, realVec v ∈ V → a ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) :
    0 ≤ (fun i ↦ |realVec a i|) ∧ Covers V p h (fun i ↦ |realVec a i|) 1 := by
  refine ⟨fun _ ↦ abs_nonneg _,fun q hq hn hc ↦ ?_⟩
  have hne : a ⬝ᵥ q ≠ 0 := by
    intro hz
    have he := Int.modEq_iff_dvd.mp (ha q hq.elementary.mem)
    rw [hz,sub_zero] at he
    exact hc he
  have h₁ : (1 : ℝ) ≤ |realVec a ⬝ᵥ realVec q| := by
    rw [realVec_dot]
    exact_mod_cast (show 1 ≤ |a ⬝ᵥ q| from Int.add_one_le_of_lt (abs_pos.mpr hne))
  refine h₁.trans ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_))
  have hi : 0 ≤ realVec q i := by
    rw [realVec_apply]
    exact_mod_cast (show 0 ≤ q i from hn i)
  rw [abs_mul,abs_of_nonneg hi]

def fractionalCosts (V : Submodule ℝ (ι → ℝ)) (p : ℕ) (h : ι → ℤ) (x : ι → ℝ) : Set ℝ :=
  {t | ∃ c : ι → ℝ, 0 ≤ c ∧ Covers V p h c 1 ∧ c ⬝ᵥ x = t}

def representativeCosts (V : Submodule ℝ (ι → ℝ)) (p : ℕ) (h : ι → ℤ) (x : ι → ℝ) : Set ℝ :=
  {t | ∃ a : ι → ℤ, (∀ v : ι → ℤ, realVec v ∈ V → a ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
    cost (realVec a) x = t}

/-- The two optimal values satisfy the factor bound even when the fractional value is zero. -/
theorem representativeGap [Fintype κ] {T : Matrix κ ι ℤ} (ht : T.IsTotallyUnimodular)
    (hp : p = 2 ∨ p = 3) (hb : ∀ q, Circuit (null T) q → |h ⬝ᵥ q| ≤ 3)
    (hx : x ∈ null T) (hn : 0 ≤ x) :
    sInf (fractionalCosts (null T) p h x) ≤ sInf (representativeCosts (null T) p h x) ∧
    sInf (representativeCosts (null T) p h x) ≤ 1170 * sInf (fractionalCosts (null T) p h x) := by
  have hs : representativeCosts (null T) p h x ⊆ fractionalCosts (null T) p h x := by
    rintro t ⟨a,ha,rfl⟩
    obtain ⟨hnn,hcov⟩ := representativeCovers ha
    exact ⟨_,hnn,hcov,rfl⟩
  have he : (representativeCosts (null T) p h x).Nonempty :=
    ⟨_,h,fun _ _ ↦ Int.ModEq.refl _,rfl⟩
  have hl : BddBelow (fractionalCosts (null T) p h x) := by
    refine ⟨0,?_⟩
    rintro t ⟨c,hc,_,rfl⟩
    exact sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hn i)
  refine ⟨csInf_le_csInf hl he hs,?_⟩
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0 : ℝ) < 1170)]
  apply le_csInf (he.mono hs)
  rintro t ⟨c,hc,hcov,rfl⟩
  obtain ⟨a,ha,hcost⟩ := representingCongruence ht hp hb hx hn hc hcov
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1170),mul_comm]
  exact (csInf_le (hl.mono hs) ⟨a,ha,rfl⟩).trans hcost

end GroupOptimization.TrimodularIP.Representatives
