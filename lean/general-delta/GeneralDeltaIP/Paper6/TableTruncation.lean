import GeneralDeltaChallenges.Paper6Closure
import GeneralDeltaIP.Paper6.TableProjection
import GeneralDeltaIP.Paper6.TableScalar
import GeneralDeltaIP.FlowRestrict.Cut

/-! # Sublist closure, empty dyadic gaps and the counted scan -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns GroupConstrainedIP Ports
open Flow.Tables.Limit
open scoped Classical

variable {X G : Type} [AddCommGroup G]

theorem restrict_of_closed {T : Menu G} (ex : T.Exchange) {P : Fin T.size → Prop}
    (closed : ∀ i j k l, P i → P j → Between (T.q i) (T.q j) (T.q k) →
      T.q k + T.q l = T.q i + T.q j → T.c k + T.c l ≤ T.c i + T.c j → P k) :
    Realization (restrict T P) := by
  obtain ⟨D,ok⟩ := family_minimum (restrict T P) (fun i _ ↦ T.valid i)
  refine ⟨D,ok,?_⟩
  intro a b
  obtain ⟨i,hi,qa,ga,ca⟩ := ok.row a
  obtain ⟨j,hj,qb,gb,cb⟩ := ok.row b
  simp only [restrict] at hi qa ga ca hj qb gb cb
  rw [qa,ga,ca,qb,gb,cb]
  obtain ⟨d,v,g,w,q,h,c,good,sub⟩ := ex i j
  refine ⟨d,v,g,w,q,h,c,good,fun S ↦ ?_⟩
  obtain ⟨_,⟨k,qk,hk,rfl⟩,ck⟩ := sub S
  obtain ⟨_,⟨l,ql,_,rfl⟩,cl⟩ := sub Sᶜ
  have mid : Between (T.q i) (T.q j) (T.q k) := by
    have z := conformal_subsum (c := v)
      (fun a _ ↦ ConformalWithin (good a).2 (good a).1.2) (subset_univ S)
    rw [q] at z
    intro u
    have a := z u
    rw [qk]
    simp only [Pi.sub_apply,Pi.add_apply] at a ⊢
    omega
  have price : T.c k + T.c l ≤ T.c i + T.c j := by
    apply (add_le_add ck cl).trans
    rw [add_add_add_comm,sum_add_sum_compl,c]
    omega
  have keys : T.q k + T.q l = T.q i + T.q j := by
    rw [qk,ql,add_add_add_comm,sum_add_sum_compl,q]; abel
  have pk := closed _ _ _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2 mid keys price
  obtain ⟨r,qr,hr,cr⟩ := ok.best k (mem_filter.mpr ⟨mem_univ _,pk⟩)
  exact ⟨_,⟨r,qr.trans qk,hr.trans hk,rfl⟩,cr.trans ck⟩

theorem boxRestriction : BoxRestriction := by
  intro G _ T l u ex
  apply restrict_of_closed ex
  exact fun _ _ k _ a b mid _ _ ↦ box_mid a b (T.valid k) mid

omit [AddCommGroup G] in
theorem affine_tilt {T : Menu G} (f : Triple →+ ℚ) (a b : ℚ) (ha : 0 ≤ a)
    (nn : ∀ i, 0 ≤ a * T.c i + f (T.q i) + b) :
    Tilt T (fun i ↦ a * T.c i + f (T.q i) + b) := by
  refine ⟨nn,?_⟩
  intro i j k l eq le
  have e := congrArg f eq
  rw [map_add,map_add] at e
  have c : (T.c i : ℚ) + T.c j ≤ T.c k + T.c l := by exact_mod_cast le
  linarith [mul_le_mul_of_nonneg_left c ha]

theorem scan_ok {m : ℕ} (w : Fin m → ℚ) (t : ℚ) (pos : 0 < t) (k : ℕ)
    (g : ∃ j ≤ k, ∀ i, w i ≤ 2*(t / 2^j) → w i ≤ t / 2^j) :
    t / 2^k ≤ (scan w t k).1 ∧ (scan w t k).1 ≤ t ∧
      (scan w t k).2 ≤ k*(2*m+3) ∧
      ∀ i, w i ≤ 2*(scan w t k).1 → w i ≤ (scan w t k).1 := by
  induction k generalizing t with
  | zero =>
    obtain ⟨j,hj,ok⟩ := g
    have : j = 0 := by omega
    subst j
    simpa [scan] using ok
  | succ k ih =>
    rw [scan]
    split
    next yes =>
      have low := anti pos (Nat.zero_le (k+1))
      simp only [level,pow_zero,div_one] at low
      exact ⟨low,le_rfl,by simp [Nat.succ_mul],yes⟩
    next no =>
      obtain ⟨j,hj,ok⟩ := g
      cases j with
      | zero => exact False.elim (no (by simpa using ok))
      | succ j =>
        have eq (a : ℕ) : t / 2^(a+1) = t/2 / 2^a := by
          rw [pow_succ]; field_simp
        rw [eq] at ok
        obtain ⟨low,high,n,good⟩ := ih (t/2) (by positivity) ⟨j,by omega,ok⟩
        rw [eq]
        exact ⟨low,high.trans (by linarith),by rw [Nat.succ_mul k]; exact Nat.add_le_add_right n _,good⟩

theorem truncation : Truncation := by
  intro G _ T w t ex tilt pos
  obtain ⟨k,ok⟩ := gap univ w t pos (m := T.size) (by simp)
  obtain ⟨low,high,cost,free⟩ := scan_ok w t pos T.size
    ⟨k.val,by omega,fun i ↦ ok i (mem_univ _)⟩
  refine ⟨low,high,cost,restrict_of_closed ex ?_⟩
  intro i j a b hi hj _ q c
  apply free
  linarith [tilt.1 b,tilt.2 a b i j q c]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
