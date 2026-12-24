import TrimodularIP.Rounding.InitialScale

/-! # Discard expensive rays before selecting the dyadic target (Lemma 8.9) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Batching.System

open Circuits Matrix Finset
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} [Fintype ι] [Fintype τ]
  {X : System ι κ n} {T : ℝ} {z : Fin n → ℝ} {r : τ → Fin n → ℤ} {w : τ → ℝ}

/-- The cheap subpacking keeps precisely the original coefficients of
loss at most ε. The removed mass is bounded before any discretization. -/
theorem cheap_subpacking (hL : X.L z ≤ 2) (hp : Packing X.D z r w) :
    ∃ u : τ → ℝ, (∀ i, u i = if X.L (realVec (r i)) ≤ X.ε then w i else 0) ∧
      Packing X.D z r u ∧ (∑ i, w i) - (∑ i, u i) ≤ 2 / X.ε := by
  let u := fun i ↦ if X.L (realVec (r i)) ≤ X.ε then w i else 0
  have hu : 0 ≤ u := by
    intro i
    unfold u
    split
    · exact hp.nonneg i
    · exact le_rfl
  have hle : u ≤ w := by
    intro i
    unfold u
    split
    · exact le_rfl
    · exact hp.nonneg i
  refine ⟨u,fun _ ↦ rfl,⟨hu,fun i hi ↦ hp.rays i (hi.trans_le (hle i)),
    (placement_mono hu hle hp.rays).trans hp.below⟩,?_⟩
  apply (le_div_iff₀ X.threshold_pos).mpr
  apply le_trans _ ((X.price.mono hp.below).trans hL)
  rw [← sum_sub_distrib,sum_mul,displacement,map_sum]
  apply sum_le_sum
  intro i _
  rw [map_smul,smul_eq_mul]
  by_cases h : X.L (realVec (r i)) ≤ X.ε
  · simp only [u,ite_eq_left h,sub_self,zero_mul]
    rcases (show 0 ≤ w i from hp.nonneg i).eq_or_lt with he|he
    · rw [← he,zero_mul]
    exact mul_nonneg he.le (X.price _ (hp.rays i he).nonneg)
  simp only [u,ite_eq_right h,sub_zero]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hp.nonneg i)

/-- The second filter in the general initial-list construction acts
as the identity once every copy has already passed the price test. -/
private theorem keep_list {s : Rays n} (hs : X.ListOK s) : X.keep s = s := by
  induction s using Multiset.induction_on with
  | empty => simp [keep]
  | cons x s ih =>
    have hx := (hs x (Multiset.mem_cons_self _ _)).2.2
    have ht := ih (fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy))
    have e : X.keep (x ::ₘ s) = x ::ₘ X.keep s := Multiset.filter_cons_of_pos _ hx
    rw [e,ht]

/-- Normalize the cheap packing to weight T, then round down at a
strictly finer scale than 1/T. The cheap list itself weighs at least T−1. -/
theorem cheap_start (hR : ∀ i, |(stacked X.D X.F *ᵥ z) i| ≤ 1) (hL : X.L z ≤ 2)
    (hp : Packing X.D z r w)
    (hr : ∀ i, 0 < w i → Fixed X.D X.I (realVec (r i)) ∧ X.H (realVec (r i)) = X.q)
    (hT : 1 ≤ T) (hweight : T + 2 / X.ε ≤ ∑ i, w i) :
    ∃ (k : ℕ) (s : Rays n), scale T k < 1/T ∧ X.Stage T (scale T k) s z 0 ∧
      T - 1 ≤ scale T k * s.card ∧ scale T k * s.card ≤ T := by
  obtain ⟨u,hu,hpu,hl⟩ := cheap_subpacking hL hp
  have htotal : T ≤ ∑ i, u i := by linarith
  have ht : 0 < T := by linarith
  obtain ⟨k, hk⟩ := small_scale hT (Fintype.card τ)
  have hd := scale_pos ht (k+1)
  have hs : scale T (k+1) < scale T k := by linarith [scale_double T k]
  have hsmall := (mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg _)).trans hk
  have hfine : scale T (k+1) < 1/T := by
    apply hs.trans_le
    rw [le_div_iff₀ ht,mul_comm]
    exact scale_upper ht k
  obtain ⟨m, hm, hlo, hup⟩ := multiplicities hpu.nonneg ht htotal hd hsmall
  have hok : X.ListOK (copies r m) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_copies hx
    have hui : 0 < u i := lt_of_lt_of_le (by positivity) (hm i)
    have hcheap : X.L (realVec (r i)) ≤ X.ε := by
      by_contra hn
      rw [hu,ite_eq_right hn] at hui
      exact lt_irrefl _ hui
    have hwi : 0 < w i := by rwa [hu,ite_eq_left hcheap] at hui
    exact ⟨hp.rays i hwi,(hr i hwi).1,(hr i hwi).2,hcheap⟩
  rw [← card_copies r m] at hlo hup
  refine ⟨k+1,copies r m,hfine,?_,hlo,hup⟩
  have hbelow : realMat X.D *ᵥ (scale T (k+1) • totalVec (copies r m)) ≤ realMat X.D *ᵥ z := by
    rw [total_copies]
    exact (placement_mono (fun i ↦ mul_nonneg hd.le (Nat.cast_nonneg _)) hm hpu.rays).trans hpu.below
  have stage := initial_list (X := X) hR hL hd (fun x hx ↦
    ⟨(hok x hx).1,(hok x hx).2.1,(hok x hx).2.2.1⟩) hbelow hlo hup
  rwa [keep_list hok] at stage

end GroupOptimization.TrimodularIP.Batching.System
