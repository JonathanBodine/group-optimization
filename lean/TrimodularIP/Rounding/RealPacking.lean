import TrimodularIP.Rounding.Rays

/-!
# Bounding a linear form on a real packing (lem:round)

The dependency on the absolute integral bound of thm:integral is explicit.
The two small-loss roundings have scale 6/100, and each costs at most six
in the discrepancy of any row.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset
open scoped Classical

variable {ι κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
  {L H : (Fin n → ℝ) →ₗ[ℝ] ℝ}

theorem ConePrice.mono (hL : ConePrice D L) {x y : Fin n → ℝ}
    (hxy : realMat D *ᵥ x ≤ realMat D *ᵥ y) : L x ≤ L y := by
  have h := hL (y - x) (by rw [mulVec_sub]; exact sub_nonneg.mpr hxy)
  rwa [map_sub, sub_nonneg] at h

/-- An integral vector of loss at most one excludes every integral target
in the slab on its support face. -/
theorem excludeTargetOnFace (hL : ConePrice D L) (hno : NoCheapTarget D F γ L)
    {v : Fin n → ℤ} (hn : 0 ≤ realMat D *ᵥ realVec v) (hv : L (realVec v) ≤ 1)
    (w : Fin n → ℤ) (hw : OnSupportFace D (realVec v) (realVec w))
    (hq : InQ3 D F (realVec w)) : ¬ TargetResidue γ w := by
  intro hr
  apply (hno w hq hr).not_ge
  apply le_trans _ hv
  apply hL.mono
  intro i
  by_cases hi : (realMat D *ᵥ realVec v) i = 0
  · exact (hw.2 i hi).le.trans hi.ge
  have hp := lt_of_le_of_ne (show 0 ≤ (realMat D *ᵥ realVec v) i from hn i) (Ne.symm hi)
  apply (hq.1 i).2.trans
  rw [← realVec_mulVec, realVec_apply] at hp ⊢
  have hi' : 0 < (D *ᵥ v) i := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ (D *ᵥ v) i by omega)

namespace Packing

private theorem formOnSum {b : ℝ} {s : Multiset (Fin n → ℤ)}
    (hf : ∀ r ∈ s, (Charged γ r → H (realVec r) ≤ b) ∧
      (¬Charged γ r → H (realVec r) = 0)) :
    H (realVec s.sum) ≤ b * (s.filter (Charged γ)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr := hf r (Multiset.mem_cons_self _ _)
    have hs := ih fun q hq ↦ hf q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.sum_cons, realVecAdd, map_add]
    by_cases h : Charged γ r
    · rw [Multiset.filter_cons_of_pos _ h, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [hr.1 h]
    · rw [Multiset.filter_cons_of_neg _ h, hr.2 h, zero_add]
      exact hs

private theorem joinedDiscrepancy {z s v w : Fin n → ℝ}
    (hm : ∀ i, |(stacked D F *ᵥ z) i| ≤ 2)
    (hv : ∀ i, |(stacked D F *ᵥ (v - (6 / 100 : ℝ) • s)) i| ≤ 6)
    (hw : ∀ i, |(stacked D F *ᵥ (w - (6 / 100 : ℝ) • (z - s))) i| ≤ 6) :
    ∀ i, |(stacked D F *ᵥ (v + w)) i| ≤ 13 := by
  intro i
  specialize hv i
  specialize hw i
  specialize hm i
  simp only [mulVec_add, mulVec_sub, mulVec_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, abs_le] at hv hw hm ⊢
  constructor <;> linarith

variable [Fintype ι] [Fintype κ]

/-- Discrepancy of a represented form. The representation only needs to hold
at the packed vector and the chosen outcome, not on the entire vector space. -/
private theorem representedError {s v : Fin n → ℝ} {a t : ℝ} (c : ι ⊕ κ → ℝ)
    (hc : ∑ i, |c i| ≤ a)
    (hs : H s = c ⬝ᵥ (stacked D F *ᵥ s))
    (hv : H v = c ⬝ᵥ (stacked D F *ᵥ v))
    (hd : ∀ i, |(stacked D F *ᵥ (v - t • s)) i| ≤ 6) : |H v - t * H s| ≤ 6 * a := by
  have he : H v - t * H s = c ⬝ᵥ (stacked D F *ᵥ (v - t • s)) := by
    rw [hv, hs, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [he, dotProduct]
  calc
    _ ≤ ∑ i, |c i * (stacked D F *ᵥ (v - t • s)) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 6 * |c i| := sum_le_sum fun i _ ↦ by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc (by norm_num)

end Packing

variable [Fintype ι] [Fintype κ]

/-- **Bounding a linear form on a real packing** (lem:round), relative to
thm:integral. The larger query limits are both 2. The argument needs no
nonnegativity assumption on H, and the lower bound on b may be zero. -/
theorem realPackingBound {R : ℕ} (h : RoundingRows D F γ) (htu : D.IsTotallyUnimodular)
    (hI : IntegralWeightBound D F γ R) (hL : ConePrice D L)
    (hno : NoCheapTarget D F γ L) {z s : Fin n → ℝ}
    (hz : ∀ i, |(stacked D F *ᵥ z) i| ≤ 2) (hl : L z ≤ 2)
    (hs : 0 ≤ realMat D *ᵥ s) (hle : realMat D *ᵥ s ≤ realMat D *ᵥ z)
    {a b : ℝ} (hb : 0 ≤ b)
    (hr : ∀ r, PositionRay D r → OnSupportFace D s (realVec r) →
      (Charged γ r → H (realVec r) ≤ b) ∧ (¬Charged γ r → H (realVec r) = 0))
    (hc : ∃ c : ι ⊕ κ → ℝ, ∑ i, |c i| ≤ a ∧
      ∀ x, OnSupportFace D s x → H x = c ⬝ᵥ (stacked D F *ᵥ x)) :
    H s ≤ 100 / 6 * (b * R + 6 * a) := by
  have ht : (0 : ℝ) ≤ 6 / 100 := by norm_num
  have hd : 0 ≤ realMat D *ᵥ (z - s) := by rw [mulVec_sub]; exact sub_nonneg.mpr hle
  obtain ⟨v, hv, hvL, hvd⟩ := roundingSmallLoss h hs L ht
  obtain ⟨w, hw, hwL, hwd⟩ := roundingSmallLoss h hd L ht
  obtain ⟨p, hp, hps⟩ := decomposePositionVector h htu hv.1
  obtain ⟨q, hq, hqs⟩ := decomposePositionVector h htu hw.1
  have hpq : ∀ r ∈ p + q, PositionRay D r := fun r hr' ↦
    (Multiset.mem_add.mp hr').elim (hp r) (hq r)
  have hsum : realVec (p + q).sum = realVec v + realVec w := by
    rw [Multiset.sum_add, hps, hqs, realVecAdd]
  have h13 : ∀ i, |(stacked D F *ᵥ realVec (p + q).sum) i| ≤ 13 := by
    rw [hsum]
    exact Packing.joinedDiscrepancy hz hvd hwd
  have h1 : L (realVec (p + q).sum) ≤ 1 := by
    rw [hsum, map_add]
    rw [map_sub] at hwL
    linarith
  have hbound := hI (p + q) hpq h13 (excludeTargetOnFace hL hno (positionRaySum_nonneg hpq) h1)
  rw [Multiset.filter_add, Multiset.card_add] at hbound
  have hcount : ((p.filter (Charged γ)).card : ℝ) ≤ R := by
    exact_mod_cast (show (p.filter (Charged γ)).card ≤ R by omega)
  have hvb : H (realVec v) ≤ b * R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hcount hb)
    rw [← hps]
    apply Packing.formOnSum
    intro r hr'
    have hface := positionRaySum_face hp hr'
    rw [hps] at hface
    exact hr r (hp r hr') (hv.trans hface)
  obtain ⟨c, hc, hrepr⟩ := hc
  have herror := Packing.representedError c hc
    (hrepr s (OnSupportFace.of_le hs le_rfl)) (hrepr (realVec v) hv)
    (t := 6 / 100) hvd
  linarith [(abs_le.mp herror).1]

end GroupOptimization.TrimodularIP
