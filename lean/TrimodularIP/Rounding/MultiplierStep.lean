import TrimodularIP.Rounding.Multiplier

/-! # Perturbing one positive multiplier in Lemma 8.4 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Marked

open Circuits Sites Representatives Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {c : (ι → ℝ) →ₗ[ℝ] ℝ} {X : κ → ι} {a : κ → ℝ}

/-- A positive multiplier at a mark used by a positive circuit forces a
tight circuit there. Lower just this copy of the mark by at most 10⁶
times the minimum slack among circuits through it. -/
theorem tight_of_positive (hv : UnitSpace V) (ha : a ∈ Set.Icc 0 1)
    (hprice : Price V (adjusted X c a))
    (hmin : ∀ b : κ → ℝ, b ∈ Set.Icc 0 1 → Price V (adjusted X c b) → ∑ k, a k ≤ ∑ k, b k)
    (i : κ) (hi : 0 < a i)
    (hthrough : ∃ q, Circuit V q ∧ 0 ≤ q ∧ q (X i) ≠ 0) :
    ∃ q, Circuit V q ∧ 0 ≤ q ∧ q (X i) ≠ 0 ∧ adjusted X c a (realVec q) = 0 := by
  obtain ⟨r, ⟨hr, hp, hri⟩, hleast⟩ :=
    Set.exists_min_image _ (fun r ↦ adjusted X c a (realVec r))
      (finite_through hv (X i)) hthrough
  refine ⟨r,hr,hp,hri,?_⟩
  have hn := hprice _ hr.elementary.mem (show 0 ≤ realVec r from fun j ↦ by simpa using hp j)
  by_contra he
  have hpos := lt_of_le_of_ne hn (Ne.symm he)
  let ε := min (a i) (10^6 * adjusted X c a (realVec r))
  have hε : 0 < ε := lt_min hi (by positivity)
  let b := fun k ↦ a k - if k = i then ε else 0
  have hb : b ∈ Set.Icc 0 1 := by
    constructor <;> intro k
    · by_cases hk : k = i
      · subst k
        simp [b,ε]
      · simpa [b,hk] using ha.1 k
    · exact le_trans (sub_le_self _ (by split <;> positivity)) (ha.2 k)
  have change (x : ι → ℝ) :
      adjusted X c b x = adjusted X c a x - (ε / 10^6) * x (X i) := by
    have ht (k : κ) : ((1 - b k) / 10^6) * x (X k) =
        ((1 - a k) / 10^6) * x (X k) + if k = i then (ε / 10^6) * x (X i) else 0 := by
      by_cases hk : k = i
      · subst k; simp [b]; ring
      · simp [b,hk]
    simp only [adjusted_apply,ht,sum_add_distrib]
    simp [sub_sub]
  have hpb : Price V (adjusted X c b) := by
    apply price_of_circuits hv
    intro q hq hqp
    rw [change, realVec_apply]
    by_cases hz : q (X i) = 0
    · simpa [hz] using hprice _ hq.elementary.mem (fun j ↦ by simpa using hqp j)
    rw [(binary hv hq hqp (X i)).resolve_left hz, Int.cast_one, mul_one]
    apply sub_nonneg.mpr
    apply le_trans _ (hleast q ⟨hq,hqp,hz⟩)
    exact (div_le_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact min_le_right _ _)
  have h := hmin b hb hpb
  simp [b,sum_sub_distrib] at h
  linarith

end GroupOptimization.TrimodularIP.Marked
