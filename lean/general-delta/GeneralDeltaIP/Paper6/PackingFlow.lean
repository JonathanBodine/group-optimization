import GeneralDeltaIP.Paper6.PackingPrice
import GeneralDeltaIP.PeelFlow.Results
import GeneralDeltaIP.WalkDual.Results

/-! # All positive units of routed mass are covered by the catalogue -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


variable {V : Type} [Fintype V] {f : Node V → Node V → ℤ} {p : V → ℚ}
    {z : V} {k : ℤ}

theorem fare_nonneg (h : Stable.Flow f z k)
    (ok : ∀ e ∈ Peel.live f, 0 ≤ p e.1.1 + p e.2.1) : 0 ≤ fare p f := by
  apply sum_nonneg
  intro u _
  apply sum_nonneg
  intro v _
  rcases (h.2.1 u v).eq_or_lt with zero|pos
  · rw [← zero,Int.cast_zero,mul_zero]
  exact mul_nonneg (ok (u,v) (Peel.mem_live.mpr pos)) (by exact_mod_cast pos.le)

theorem fare_bound (L : Stable.Numbering V) (r : ℕ)
    (count : (Peel.live f).card ≤ r) (h : Stable.Flow f z k)
    (ok : ∀ e ∈ Peel.live f, 0 ≤ p e.1.1 + p e.2.1)
    (low : ∀ j < r, let a := Peel.state L z k f j
      0 < a.1 → 1 ≤ charge p ⟨true,extract L (Peel.path L z a.2)⟩) :
    2 * k ≤ fare p f := by
  induction r generalizing f k with
  | zero =>
    rcases h.1.eq_or_lt with k0|pos
    · simpa [← k0] using fare_nonneg h ok
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero count)
    have q := flowReach h pos
    change CanReach (Peel.live f) (z,false) (z,true) at q
    rw [emp] at q
    cases q with
    | tail _ x => simp at x
  | succ r ih =>
    rcases h.1.eq_or_lt with k0|pos
    · simpa [← k0] using fare_nonneg h ok
    obtain ⟨sub,thin⟩ := Peel.path_spec L thinRoute h pos
    have paid := distance_le (D := Peel.path L z f) (p := p)
      ⟨z,false,thin.1⟩ L (fun e he ↦ ok e (sub he)) (low 0 (Nat.succ_pos _) pos)
    let a := Peel.next L z k f
    obtain ⟨next,_,sub'⟩ := Peel.next_spec L thinRoute h
    have valid (e) (he : e ∈ Peel.live a.2) := ok e (Peel.live_mono sub' he)
    have after : 2 * a.1 ≤ fare p a.2 := by
      rcases next.1.eq_or_lt with zero|more
      · rw [show a.1 = 0 from zero.symm,Int.cast_zero,mul_zero]
        exact fare_nonneg next valid
      refine ih (Nat.le_of_lt_succ ((Peel.next_progress L thinRoute h pos more).trans_le count))
        next valid ?_
      intro j hj
      have z := low (j+1) (Nat.succ_lt_succ hj)
      rw [Peel.state_shift] at z
      exact z
    have delta : 0 ≤ (Peel.amount k f (Peel.path L z f) : ℚ) :=
      by exact_mod_cast (Peel.amount_pos pos sub).le
    unfold a at after
    rw [fare_next] at after
    simp only [Peel.next,Int.cast_sub] at after
    linarith [mul_le_mul_of_nonneg_left paid delta]

open WalkLP

theorem fare_collect (p : V → ℚ) (f : Node V → Node V → ℤ) :
    fare p f = ∑ x, p x * ∑ b, ∑ v, ((f (x,b) v : ℚ) + f v (x,b)) := by
  have incoming : (∑ i, ∑ j, p i.1 * f j i) = ∑ i, ∑ j, p j.1 * f i j := by rw [sum_comm]
  have eq : fare p f = ∑ u, p u.1 * ∑ v, ((f u v : ℚ) + f v u) := by
    simp only [fare,add_mul,mul_sum,mul_add,sum_add_distrib,incoming]
  rw [eq,Fintype.sum_prod_type]
  simp only [mul_sum]

theorem fare_total (G : Stable.Graph V) (w : V → ℤ) {Z : Solution V}
    (cert : (model G univ w).Cert Z) (p : V → ℚ) :
    ∑ z, fare p (traffic G univ Z z) = Z.q * ∑ x, p x * w x := by
  simp_rw [fare_collect]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have h := congrArg (Int.cast (R := ℚ)) ((routed G univ w Z cert).2.1 x)
  simp only [Capacity,Int.cast_sum,Int.cast_add,Int.cast_mul,Int.cast_natCast] at h
  rw [← mul_sum,h]
  ring

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
