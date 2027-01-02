import TrimodularIP.Negative.RepresentativeLawVertex
import TrimodularIP.Negative.Pack

/-! # Markov's inequality on the signed representatives in Lemma 9.2

Cut at the absolute price 60. Every positive-weight circuit has expected
price at most 30, so a single row keeps at least half the total mass.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {h : ι → ℤ} {a b : ι → ℝ}
variable {τ : Type} [Fintype τ]

namespace RepresentativeLaw

variable (L : RepresentativeLaw V a τ)

/-- Extend the coordinatewise bound to any nonnegative vector. -/
theorem expected_cost (ha : ∀ i, |a i| ≤ b i) {v : ι → ℝ} (hv : 0 ≤ v) :
    ∑ t, L.p t * cost (realVec (L.r t)) v ≤ b ⬝ᵥ v := by
  simp only [cost,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  obtain ⟨d,_,_,_,_,he⟩ := L.decomposition
  rw [he i]
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ (abs_nonneg (d i))).trans (ha i)) (hv i)

def kept (t : τ) (q : Dir V) : Prop := cost (realVec (L.r t)) (realVec q.vec) ≤ 60

variable [Fintype (Dir V)] {w : Dir V → ℝ}

def discarded (t : τ) (w : Dir V → ℝ) :=
  ∑ q, cut w (fun q ↦ ¬ L.kept t q) q

theorem split_mass (t : τ) (w : Dir V → ℝ) :
    L.discarded t w + ∑ q, cut w (L.kept t) q = ∑ q, w q := by
  rw [discarded,← sum_add_distrib]
  exact sum_congr rfl fun q _ ↦ by by_cases hq : L.kept t q <;> simp [cut,hq]

/-- The discarded weight times 60 is at most the total weighted price,
even before taking the expectation. -/
theorem loss (t : τ) (hw : 0 ≤ w) :
    60 * L.discarded t w ≤ ∑ q, w q * cost (realVec (L.r t)) (realVec q.vec) := by
  rw [discarded,mul_sum]
  apply sum_le_sum
  intro q _
  by_cases hk : L.kept t q
  · rw [cut,ite_eq_right (not_not.mpr hk),mul_zero]
    exact mul_nonneg (hw q) (sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (q.pos i))
  rw [cut,ite_eq_left hk,mul_comm]
  exact mul_le_mul_of_nonneg_left (not_le.mp hk).le (hw q)

/-- The two inequalities in the displayed Markov argument, in weighted
finite-sum form. Circuits of zero weight need no price bound. -/
theorem markov_chain (hw : 0 ≤ w) (ha : ∀ i, |a i| ≤ b i)
    (hc : ∀ q, 0 < w q → b ⬝ᵥ realVec q.vec = 30) :
    let total := ∑ t, L.p t * ∑ q, w q * cost (realVec (L.r t)) (realVec q.vec)
    (∑ t, L.p t * L.discarded t w) ≤ 1/60 * total ∧
    1/60 * total ≤ (∑ q, w q) / 2 := by
  dsimp only
  constructor
  · rw [mul_sum]
    apply sum_le_sum
    intro t _
    have hm := mul_le_mul_of_nonneg_left (L.loss t hw) (show 0 ≤ L.p t from L.nn t)
    linarith only [hm]
  have ht : ∑ t, L.p t * ∑ q, w q * cost (realVec (L.r t)) (realVec q.vec)
      ≤ 30 * ∑ q, w q := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro q _
    simp only [mul_left_comm (L.p _) (w q),← mul_sum]
    rcases (show 0 ≤ w q from hw q).eq_or_lt with hz|hz
    · simp [← hz]
    rw [mul_comm 30]
    exact mul_le_mul_of_nonneg_left ((L.expected_cost ha q.pos).trans_eq (hc q hz)) hz.le
  linarith only [ht]

/-- Some row of positive probability retains at least half the mass. -/
theorem half (hw : 0 ≤ w) (ha : ∀ i, |a i| ≤ b i)
    (hc : ∀ q, 0 < w q → b ⬝ᵥ realVec q.vec = 30) :
    ∃ t, 0 < L.p t ∧ (∑ q, w q)/2 ≤ ∑ q, cut w (L.kept t) q := by
  obtain ⟨h₁,h₂⟩ := L.markov_chain hw ha hc
  obtain ⟨t,ht⟩ : ∃ t, 0 < L.p t := by
    by_contra! hn
    have h := sum_nonpos (s := univ) (f := L.p) (fun i _ ↦ hn i)
    rw [L.mass] at h
    exact not_le.mpr zero_lt_one h
  by_contra! hn
  have heavy (s : τ) (hs : 0 < L.p s) :
      L.p s * ((∑ q, w q)/2) < L.p s * L.discarded s w :=
    mul_lt_mul_of_pos_left (by linarith only [L.split_mass s w, hn s hs]) hs
  have h : ∑ s, L.p s * ((∑ q, w q)/2) < ∑ s, L.p s * L.discarded s w := by
    refine sum_lt_sum (fun s _ ↦ ?_) ⟨t,mem_univ t,heavy t ht⟩
    rcases (show 0 ≤ L.p s from L.nn s).eq_or_lt with hz|hz
    · simp [← hz]
    exact (heavy s hz).le
  rw [← sum_mul,L.mass,one_mul] at h
  exact (not_le.mpr h) (h₁.trans h₂)

end RepresentativeLaw

end GroupOptimization.TrimodularIP.Negative
