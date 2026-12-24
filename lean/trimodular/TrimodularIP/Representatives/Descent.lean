import TrimodularIP.Representatives.Lattice

/-!
# Descending a lattice character

A character trivial on the kernel of a coordinate projection has an
integral coordinate representative on the projection. We first divide the
row by the modulus on the hidden kernel, then use the integral box theorem
for a row vanishing on that kernel. The output row is zero on every hidden
position, including when all coordinates are hidden.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {S D : Set ι} {V : Submodule ℝ (ι → ℝ)}
  {x : ι → ℝ} {p : ℕ} {h k r q : ι → ℤ}

/-- A coordinate row for the descended character. The proof quantifies
over the entire original lattice, not only its circuits. -/
def Descends (V : Submodule ℝ (ι → ℝ)) (S : Set ι) (p : ℕ) (h k : ι → ℤ) : Prop :=
  ∀ v : ι → ℤ, realVec v ∈ V → k ⬝ᵥ hide S v ≡ h ⬝ᵥ v [ZMOD p]

theorem Descends.trans (h₁ : Descends V S p h k) (h₂ : Descends (project V S) D p k r) :
    Descends V (S ∪ D) p h r := by
  intro v hv
  have hp : realVec (hide S v) ∈ project V S := by
    rw [← hide_realVec]
    exact hide_mem _ hv
  rw [← hide_hide]
  exact (h₂ _ hp).trans (h₁ _ hv)

theorem Descends.vanish (hd : Descends V S p h k) (hq : realVec q ∈ V)
    (hs : support q ⊆ S) : (p : ℤ) ∣ h ⬝ᵥ q :=
  (hd q hq).dvd_iff.mp (by rw [hide_eq_zero.mpr hs, dotProduct_zero]; exact dvd_zero _)

theorem dot_hide (hk : ∀ i ∈ S, k i = 0) (q : ι → ℤ) :
    k ⬝ᵥ hide S q = k ⬝ᵥ q := by
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · rw [hk i hi, zero_mul, zero_mul]
  · rw [hide_of_notMem _ hi]

/-- A row vanishing on an entire real fiber has a coordinate realization
on the visible positions alone. -/
theorem visibleRow (hV : UnitSpace V) (hr : ∀ v ∈ inside V S, realVec r ⬝ᵥ v = 0) :
    ∃ k : ι → ℤ, (∀ i ∈ S, k i = 0) ∧ ∀ v ∈ V, realVec k ⬝ᵥ v = realVec r ⬝ᵥ v := by
  let x : ι → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have hx : 0 ≤ x := fun i ↦ by simp only [x, Pi.zero_apply]; split <;> norm_num
  obtain ⟨z, k, hz, hl, hu, he, _, hc, _⟩ := integralBoxDuality hV (integral_row V r) hx
  have hin : z ∈ inside V S := by
    refine mem_inside.mpr ⟨hz, fun i hi ↦ ?_⟩
    by_contra hn
    have hzi : z i = 0 := le_antisymm (by simpa [x, hn] using hu i)
      (by simpa [x, hn] using hl i)
    exact hi hzi
  rw [hr _ hin] at hc
  refine ⟨k, fun i hi ↦ ?_, he⟩
  have eq : |realVec k i| * x i = 0 := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun j _ ↦ mul_nonneg (abs_nonneg (realVec k j)) (hx j))).mp hc i (mem_univ _)
  simpa [x, hi] using eq

/-- An integral character descends through a coordinate projection
exactly when it is neutral on the lattice of the hidden kernel. -/
theorem characterDescent (hV : UnitSpace V) (hp : 0 < p)
    (hn : ∀ v : ι → ℤ, realVec v ∈ V → support v ⊆ S → (p : ℤ) ∣ h ⬝ᵥ v) :
    ∃ k, (∀ i ∈ S, k i = 0) ∧ Descends V S p h k := by
  let a := (p : ℝ)⁻¹ • realVec h
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have ai : IntegralOn (inside V S) a := by
    intro v hv
    obtain ⟨hm, hs⟩ := mem_inside.mp hv
    obtain ⟨t, he⟩ := hn v hm (by simpa using hs)
    refine ⟨t, ?_⟩
    simp only [a, smul_dotProduct, smul_eq_mul, realVec_dot, he, Int.cast_mul,
      Int.cast_natCast, inv_mul_cancel_left₀ hp']
  obtain ⟨d, _, hd, _, _⟩ :=
    integralSignedMinimum (unit_inside hV S) ai (le_refl (0 : ι → ℝ))
  let r := h - (p : ℤ) • d
  have hr (v : ι → ℝ) (hv : v ∈ inside V S) : realVec r ⬝ᵥ v = 0 := by
    have cast : realVec r = realVec h - (p : ℝ) • realVec d := by
      ext i
      simp [r]
    rw [cast, sub_dotProduct, smul_dotProduct, hd v hv]
    simp only [a, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hp', sub_self]
  obtain ⟨k, hk, he⟩ := visibleRow hV hr
  refine ⟨k, hk, fun v hv ↦ ?_⟩
  have eq : k ⬝ᵥ v = r ⬝ᵥ v := by
    apply Int.cast_injective (α := ℝ)
    rw [← realVec_dot, ← realVec_dot, he _ hv]
  rw [dot_hide hk, eq, Int.modEq_iff_dvd]
  refine ⟨d ⬝ᵥ v, ?_⟩
  change h ⬝ᵥ v - (h - (p : ℤ) • d) ⬝ᵥ v = _
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_sub_cancel]

/-- The positive-support variant used at each stage of Lemma 4.2. -/
theorem descendPositive (hV : UnitSpace V) (hp : 0 < p) (hx : x ∈ V) (hx' : 0 ≤ x)
    (hn : ∀ q, Circuit V q → 0 ≤ q → support q ⊆ support x → (p : ℤ) ∣ h ⬝ᵥ q) :
    ∃ k, (∀ i ∈ support x, k i = 0) ∧ Descends V (support x) p h k := by
  apply characterDescent hV hp
  intro v hv hs
  exact fromSupportedPositive hV hx hx' hv hs (G := neutral p h) hn

/-- A fractional cover of positive circuits charged by an integral row. -/
def Covers (V : Submodule ℝ (ι → ℝ)) (p : ℕ) (h : ι → ℤ) (c : ι → ℝ) (B : ℝ) : Prop :=
  ∀ q, Circuit V q → 0 ≤ q → ¬(p : ℤ) ∣ h ⬝ᵥ q → B ≤ c ⬝ᵥ realVec q

/-- The zero-price branch of Theorem 1.2 and Proposition 4.1. The
magnitude bound on the original row and primality of p are unnecessary. -/
theorem zeroPriceRepresentative (hV : UnitSpace V) (hp : 0 < p)
    (hx : x ∈ V) (hx' : 0 ≤ x) {c : ι → ℝ} (hc : 0 ≤ c) {B : ℝ} (hB : 0 < B)
    (hcover : Covers V p h c B) (hz : c ⬝ᵥ x = 0) :
    ∃ k : ι → ℤ, (∀ v : ι → ℤ, realVec v ∈ V → k ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
      cost (realVec k) x = 0 := by
  have hn (q : ι → ℤ) (hq : Circuit V q) (hpos : 0 ≤ q) (hs : support q ⊆ support x) :
      (p : ℤ) ∣ h ⬝ᵥ q := by
    by_contra he
    have price : c ⬝ᵥ realVec q = 0 := by
      refine sum_eq_zero fun i _ ↦ ?_
      by_cases hi : q i = 0
      · simp [hi]
      have hi' : x i ≠ 0 := hs hi
      have hz' : c i * x i = 0 := (sum_eq_zero_iff_of_nonneg (s := univ)
        (fun j _ ↦ mul_nonneg (hc j) (hx' j))).mp hz i (mem_univ _)
      rw [(mul_eq_zero.mp hz').resolve_right hi', zero_mul]
    exact hB.not_ge ((hcover q hq hpos he).trans_eq price)
  obtain ⟨k, hk, hd⟩ := descendPositive hV hp hx hx' hn
  refine ⟨k, fun v hv ↦ by rw [← dot_hide hk v]; exact hd v hv, ?_⟩
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : x i = 0
  · simp [hi]
  · simp [hk i hi]

end GroupOptimization.TrimodularIP.Representatives
