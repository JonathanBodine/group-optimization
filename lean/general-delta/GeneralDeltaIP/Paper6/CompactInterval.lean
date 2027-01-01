import GeneralDeltaChallenges.Paper6Tables

/-! # Integral lifting after one Fourier–Motzkin elimination

Multiplying every right hand side by the factorial of the coefficient
bound makes every finite endpoint of a one-variable interval integral.
The same multiplier works for all systems of the given dimensions. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Compact

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open scoped Classical

variable {I : Type} [Fintype I] {m : ℕ}

/-- Every upper endpoint lies above every lower endpoint. -/
def compatible (a b : I → ℤ) : Prop :=
  (∀ i, a i = 0 → 0 ≤ b i) ∧
  ∀ i j, 0 < a i → a j < 0 → 0 ≤ -(a j)*b i + a i*b j

omit [Fintype I] in
theorem compatible_of (a b : I → ℤ) (x : ℤ) (h : ∀ i, a i*x ≤ b i) :
    compatible a b := by
  constructor
  · intro i hi
    simpa [hi] using h i
  intro i j hi hj
  have u := mul_le_mul_of_nonneg_left (h i) (neg_nonneg.mpr hj.le)
  have v := mul_le_mul_of_nonneg_left (h j) hi.le
  nlinarith

theorem restore {a b : I → ℤ} (ok : compatible a b) (bound : ∀ i, |a i| ≤ m) :
    ∃ x : ℤ, ∀ i, a i*x ≤ (m.factorial : ℤ) * b i := by
  let D : ℤ := m.factorial
  have pos : 0 < D := by unfold D; exact_mod_cast Nat.factorial_pos m
  let endpt i := (D * b i) / a i
  have endpoint (i) (h : a i ≠ 0) : a i * endpt i = D * b i := by
    apply Int.mul_ediv_cancel'
    apply dvd_mul_of_dvd_left
    apply Int.natAbs_dvd_natAbs.mp
    change (a i).natAbs ∣ (m.factorial : ℤ).natAbs
    rw [Int.natAbs_natCast]
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr h)
      (by have t := bound i; rw [← Int.natCast_natAbs] at t; exact_mod_cast t)
  have compare (i j) (hi : 0 < a i) (hj : a j < 0) : endpt j ≤ endpt i := by
    have h := mul_le_mul_of_nonneg_left (ok.2 i j hi hj) pos.le
    have eq : D * (-(a j)*b i + a i*b j) =
        (a i * -(a j)) * (endpt i - endpt j) := by
      calc
        _ = -(a j) * (D*b i) + a i * (D*b j) := by ring
        _ = _ := by rw [← endpoint i hi.ne',← endpoint j hj.ne]; ring
    rw [eq,mul_zero,mul_nonneg_iff_of_pos_left (mul_pos hi (neg_pos.mpr hj))] at h
    exact sub_nonneg.mp h
  suffices ∃ x : ℤ, (∀ i, 0 < a i → x ≤ endpt i) ∧ (∀ i, a i < 0 → endpt i ≤ x) by
    obtain ⟨x,hi,lo⟩ := this
    refine ⟨x,fun i ↦ ?_⟩
    rcases lt_trichotomy (a i) 0 with e|e|e
    · exact (mul_le_mul_of_nonpos_left (lo i e) e.le).trans_eq (endpoint i e.ne)
    · rw [e,zero_mul]; exact mul_nonneg pos.le (ok.1 i e)
    exact (mul_le_mul_of_nonneg_left (hi i e) e.le).trans_eq (endpoint i e.ne')
  by_cases up : ∃ i, 0 < a i
  · obtain ⟨i,hi⟩ := up
    obtain ⟨j,hj,minj⟩ := (univ.filter fun k ↦ 0 < a k).exists_min_image endpt
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact ⟨endpt j,fun k hk ↦ minj k (mem_filter.mpr ⟨mem_univ _,hk⟩),
      fun k ↦ compare j k (mem_filter.mp hj).2⟩
  by_cases down : ∃ i, a i < 0
  · obtain ⟨i,hi⟩ := down
    obtain ⟨j,_,maxj⟩ := (univ.filter fun k ↦ a k < 0).exists_max_image endpt
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact ⟨endpt j,fun k hk ↦ False.elim (up ⟨k,hk⟩),
      fun k hk ↦ maxj k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
  exact ⟨0,fun k hk ↦ False.elim (up ⟨k,hk⟩),fun k hk ↦ False.elim (down ⟨k,hk⟩)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Compact
