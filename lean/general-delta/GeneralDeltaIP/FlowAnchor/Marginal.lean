import GeneralDeltaChallenges.FlowAnchor

/-! # The absolute distance has increasing marginal cost along conformal steps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

variable {D : Type} {v : D → Triple}

theorem same_sign {d : Triple} (h : ∀ l, Polyhedra.ConformalTo (v l) d) (k : Fin 3) :
    (∀ l, 0 ≤ v l k) ∨ (∀ l, v l k ≤ 0) := by
  rcases le_total 0 (d k) with le|le
  · left
    intro l
    obtain ⟨z,m⟩ := h l k
    rcases le.eq_or_lt with t|t
    · exact (z t.symm).ge
    rcases mul_nonneg_iff.mp m with p|p <;> omega
  right
  intro l
  obtain ⟨z,m⟩ := h l k
  rcases le.eq_or_lt with t|t
  · exact (z t).le
  rcases mul_nonneg_iff.mp m with p|p <;> omega

theorem grows {u t : Triple} {l : D} {S U : Finset D} (sub : S ⊆ U)
    (same : ∀ k, (∀ i, 0 ≤ v i k) ∨ (∀ i, v i k ≤ 0)) :
    travel u (t + ∑ i ∈ S, v i + v l) - travel u (t + ∑ i ∈ S, v i) ≤
    travel u (t + ∑ i ∈ U, v i + v l) - travel u (t + ∑ i ∈ U, v i) := by
  unfold travel
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  simp only [Pi.add_apply,Finset.sum_apply,abs_eq_max_neg]
  rcases same k with s|s
  · have mono := sum_le_sum_of_subset_of_nonneg sub (f := fun i ↦ v i k) fun i _ _ ↦ s i
    have := s l
    omega
  have mono := sum_le_sum_of_subset_of_nonpos sub (f := fun i ↦ v i k) fun i _ _ ↦ s i
  have := s l
  omega

end GroupOptimization.GeneralDeltaIP.Flow.Tables
