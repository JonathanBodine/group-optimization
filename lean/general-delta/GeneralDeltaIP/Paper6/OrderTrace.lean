import GeneralDeltaIP.Paper6.OrderMedian

/-! # The logarithmic number of cuts per coarse block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

open Finset Flow.Orders GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open scoped Classical


variable {n : ℕ} {d : Space n} {A B X Y : Finset (Fin n)} {k l r t C : ℕ}
    {T : Trace d} {a : ℚ}

theorem refine_block (time : T.t T.last ≤ 3*C)
    (bound : r + 2*l ≤ splits C) (span : Narrow T A k (granule t))
    (solve : ∀ X ⊆ A, Narrow T X k (granule (t+l)) → Seek T C r X) :
    Seek T C (r + 2*l) A := by
  induction l generalizing t A with
  | zero => exact solve _ Subset.rfl span
  | succ l ih =>
    rw [show r + 2*(l+1) = r+2*l+2 by omega]
    refine bisect time (by unfold granule; positivity) span (by omega) ?_
    intro X sub narrow
    have sm : Narrow T X k (granule (t+1)) := by
      rwa [show granule (t+1) = granule t / 2 by simp [granule,pow_succ,div_div]]
    refine ih (by omega) sm ?_
    intro Y sub' hy
    refine solve _ (sub'.trans sub) ?_
    rwa [show t+(l+1) = t+1+l by omega]

theorem sweep_all (time : T.t T.last ≤ 3*C) (pos : 1 ≤ C)
    (small : T.Small A (granule (depth C))) : Seek T C 0 A := by
  intro form c
  have all := all_blocks time
  have h := Trace.sweep small form (by unfold granule; positivity) (short pos) (tiny _) all
  refine h.raise (by unfold nesting; omega) ?_
  intro X good
  refine ⟨good.1,inside_le.trans ((T.via_suffix good.2 good.1 all).trans ?_)⟩
  simp only [Nat.sub_zero] at c
  unfold budget
  omega

theorem refine_all (time : T.t T.last ≤ 3*C) (pos : 1 ≤ C)
    (bound : l ≤ blocks C)
    (small : ∀ i, l ≤ i → i < blocks C → Narrow T A i (granule (depth C))) :
    Seek T C (2*depth C * l) A := by
  induction l generalizing A with
  | zero =>
    refine sweep_all time pos ?_
    intro i j hj
    have within : i < blocks C := by
      obtain ⟨a,_,b⟩ := mem_filter.mp hj
      rw [← b]
      exact all_blocks time _ (Nat.le_of_lt_succ (mem_range.mp a))
    exact small i (Nat.zero_le _) within j hj
  | succ l ih =>
    rw [Nat.mul_succ]
    refine refine_block (t := 0) (k := l) time ?_ ?_ ?_
    · rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ bound
    · simpa [granule] using block_span T A l
    intro X sub ok
    refine ih (by omega) ?_
    intro j hj h
    rcases hj.eq_or_lt with rfl|gt
    · simpa using ok
    exact (small j gt h).sub sub

def formulas (C : ℕ) := nesting C + splits C

theorem cover (time : T.t T.last ≤ 3*C) (pos : 1 ≤ C) :
    Chain d (formulas C) (fun X ↦ T.changes X ≤ limit C) univ ∅ := by
  have seek : Seek T C (splits C) univ := refine_all time pos le_rfl (by intros; omega)
  have h := seek Form.all (by simp [Trace.changes,Trace.jump])
  refine h.raise le_rfl ?_
  intro X hx
  have eq : within T univ X = T.changes X := by simp [within,Trace.changes]
  rw [← eq]
  exact hx.2.trans (enough pos)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Orders
