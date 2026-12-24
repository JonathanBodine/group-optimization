import TrimodularIP.Rounding.MeanDegree

/-! # The average-degree form of Turán's bound for Lemma 8.7 -/

noncomputable section
namespace GroupOptimization.TrimodularIP.LocalCounting

open Finset SimpleGraph
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Apply Turán's edge bound to the complement and sum degrees. The
multiplicative form is valid for the empty graph as well. -/
theorem turan_average (G : SimpleGraph ι) {A : ℕ}
    (hmax : ∀ S : Finset ι, G.IsIndepSet (S : Set ι) → S.card ≤ A) :
    (Fintype.card ι : ℝ) ≤ (meanDegree G + 1) * A := by
  have cf : Gᶜ.CliqueFree (A+1) := by
    intro S hS
    have h := hmax S (by simpa using hS.isClique)
    rw [hS.card_eq] at h
    omega
  by_cases hn : Fintype.card ι = 0
  · simp [meanDegree,hn]
  have ha : 1 ≤ A := by
    by_contra! h
    rw [show A = 0 by omega,zero_add,cliqueFree_one,← Fintype.card_eq_zero_iff] at cf
    exact hn cf
  have ht := (Nat.mul_le_mul_left (2 * A) cf.card_edgeFinset_le).trans mul_turanNumber_le
  rw [mul_comm 2 A,mul_assoc,← sum_degrees_eq_twice_card_edges] at ht
  have ht' : (A : ℝ) * (∑ v, (Gᶜ.degree v : ℝ)) ≤
      ((A - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ)^2 := by exact_mod_cast ht
  rw [Nat.cast_sub ha,Nat.cast_one] at ht'
  have hdeg (v : ι) :
      (Fintype.card ι : ℝ) ≤ (Gᶜ.degree v : ℝ) + (nbr G v).card + 1 := by
    have en : (nbr G v).card = G.degree v := by
      rw [degree,neighborFinset_eq_filter]
      rfl
    rw [en]
    exact_mod_cast (show Fintype.card ι ≤ Gᶜ.degree v + G.degree v + 1 by
      rw [degree_compl]
      omega)
  have hs := sum_le_sum (s := univ) (fun v _ ↦ hdeg v)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at hs
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (mul_le_mul_iff_left₀ hp).mp
  unfold meanDegree
  rw [mul_right_comm _ (A : ℝ),add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [ht',mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) A)]

end GroupOptimization.TrimodularIP.LocalCounting
