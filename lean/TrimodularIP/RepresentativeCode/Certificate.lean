import TrimodularIP.RepresentativeCode.Box
import TrimodularIP.Representatives.SwitchBound
import TrimodularIP.Toolkit.Residual

/-! # The box certificate when neither decomposition contains an offending circuit -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Toolkit

variable {T : Mat ℤ m n} {x g z q : Fin n → ℤ} {S : Set (Fin n)}
    {b : (Fin n → ℝ) →ₗ[ℝ] ℝ} {δ : ℝ} {V : Submodule ℝ (Fin n → ℝ)}

def Offends (S : Set (Fin n)) (b : (Fin n → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ)
    (g q : Fin n → ℤ) := Function.support q ⊆ S ∧ b (realVec q) < δ ∧ g ⬝ᵥ q ≠ 0

theorem majorizesTerm (hp : 0 < δ) (hb : ∀ x ∈ V, 0 ≤ x → 0 ≤ b x)
    (hg : ∀ q, Circuits.Circuit V q → |g ⬝ᵥ q| ≤ 3)
    (hq : Circuits.Circuit V q) (hn : 0 ≤ q) (he : ¬ Offends S b δ g q) :
    |row (realVec g) (realVec q)| ≤ majorant S b δ (realVec q) := by
  have hnn : 0 ≤ realVec q := fun i ↦ by simpa using hn i
  have h0 : 0 ≤ 3/δ := by positivity
  have hcost := mul_nonneg h0 (hb _ hq.elementary.mem hnn)
  have hsum : 0 ≤ ∑ i ∈ (Sᶜ : Set (Fin n)).toFinset, realVec q i :=
    sum_nonneg fun i _ ↦ hnn i
  have hbound : |realVec g ⬝ᵥ realVec q| ≤ 3 := by
    rw [realVec_dot]
    exact_mod_cast hg _ hq
  rw [majorant_eval]
  change |realVec g ⬝ᵥ realVec q| ≤ _
  by_cases hs : Function.support q ⊆ (S : Set (Fin n))
  · by_cases low : b (realVec q) < δ
    · have hz : g ⬝ᵥ q = 0 := by by_contra hh; exact he ⟨hs,low,hh⟩
      rw [realVec_dot,hz,Int.cast_zero,abs_zero]
      linarith!
    have hle := mul_le_mul_of_nonneg_left (not_lt.mp low) h0
    rw [div_mul_cancel₀ _ hp.ne'] at hle
    linarith!
  obtain ⟨i,hi,hnot⟩ := Set.not_subset.mp hs
  have one : (1 : ℝ) ≤ realVec q i := by
    have : 0 ≤ q i := hn i
    change q i ≠ 0 at hi
    rw [realVec_apply]
    exact_mod_cast (show (1 : ℤ) ≤ q i by omega)
  have hi' : i ∈ (Sᶜ : Set (Fin n)).toFinset := by simpa using hnot
  have hle := one.trans (single_le_sum (f := realVec q) (fun j _ ↦ hnn j) hi')
  linarith!

theorem positive_direction (ht : T.IsTotallyUnimodular) (hz : T *ᵥ z = 0)
    (hn : 0 ≤ z) (i : Fin n) :
    directions ht hz i = 0 ∨
      (Circuits.Circuit (null T) (directions ht hz i) ∧ 0 ≤ directions ht hz i) := by
  rcases terms ht hz i with h|h
  · exact .inl h.2
  exact .inr ⟨h.2.1,nonneg_of_conforms (fun j ↦ by simpa using hn j) h.2.2⟩

theorem price_bound (ht : T.IsTotallyUnimodular) (hz : T *ᵥ z = 0) (hn : 0 ≤ z)
    (hp : 0 < δ) (hb : ∀ x ∈ null T, 0 ≤ x → 0 ≤ b x)
    (hg : ∀ q, Circuits.Circuit (null T) q → |g ⬝ᵥ q| ≤ 3)
    (he : ∀ i, ¬ Offends S b δ g (directions ht hz i)) :
    |row (realVec g) (realVec z)| ≤ majorant S b δ (realVec z) := by
  have hs : realVec z =
      ∑ i, (coefficients ht hz i : ℝ) • realVec (directions ht hz i) := by
    calc
      _ = realVec (∑ i, coefficients ht hz i • directions ht hz i) := congrArg _ (expansion ht hz).symm
      _ = _ := by ext; simp [Finset.sum_apply]
  rw [hs,map_sum,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rcases terms ht hz i with h|⟨h1,h2,h3⟩
  · simp [h.1]
  have hp' : 0 ≤ (coefficients ht hz i : ℝ) := by exact_mod_cast h1.le
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_nonneg hp']
  exact mul_le_mul_of_nonneg_left (majorizesTerm hp hb hg h2
    (nonneg_of_conforms (fun j ↦ by simpa using hn j) h3) (he i)) hp'

theorem no_offense (ht : T.IsTotallyUnimodular) (hx' : T *ᵥ x = 0)
    (hp : 0 < δ) (hb : ∀ x ∈ null T, 0 ≤ x → 0 ≤ b x)
    (hg : ∀ q, Circuits.Circuit (null T) q → |g ⬝ᵥ q| ≤ 3)
    (hz : BestBox T 0 0 (-x) x g z)
    (he : ∀ v, (v = x+z ∨ v = x-z) → ∀ h : T *ᵥ v = 0,
      ∀ i, ¬ Offends S b δ g (directions ht h i)) :
    ∀ y ∈ null T, -realVec x ≤ y → y ≤ realVec x →
      realVec g ⬝ᵥ y ≤ majorant S b δ (realVec x) := by
  intro y hy hl hu
  apply (box_real ht hz hy hl hu).trans
  have hz' : T *ᵥ z = 0 := le_antisymm hz.1.2.2.2 hz.1.2.2.1
  have h₁ : T *ᵥ (x+z) = 0 := by rw [mulVec_add,hx',hz',zero_add]
  have h₂ : T *ᵥ (x-z) = 0 := by rw [mulVec_sub,hx',hz',sub_zero]
  have p₁ := (abs_le.mp (price_bound ht h₁ (by rw [add_comm]; exact neg_le_iff_add_nonneg.mp hz.1.1)
    hp hb hg (he _ (.inl rfl) h₁))).2
  have p₂ := (abs_le.mp (price_bound ht h₂ (sub_nonneg.mpr hz.1.2.1)
    hp hb hg (he _ (.inr rfl) h₂))).1
  rw [show realVec (x + z) = realVec x + realVec z by ext; simp,map_add,map_add] at p₁
  rw [show realVec (x - z) = realVec x - realVec z by ext; simp,map_sub,map_sub] at p₂
  change row (realVec g) (realVec z) ≤ _
  linarith

end GroupOptimization.TrimodularIP.RepresentativeCode
