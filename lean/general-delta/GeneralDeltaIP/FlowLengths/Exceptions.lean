import GeneralDeltaIP.FlowLengths.Walks

/-! # Counting expensive tables and tables meeting expensive vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

variable [Fintype G]

def costs (J : Instance G) (y : J.Word) (i : Fin J.s) :=
  (J.weight i (y i) : ℚ) + (J.weight i (J.x i) : ℚ)

omit [Fintype G] in
theorem costs_nn (ok : J.Ready r) (i) : 0 ≤ costs J y i :=
  add_nonneg (by exact_mod_cast weight_nonneg ok i (y i))
    (by exact_mod_cast weight_nonneg ok i (J.x i))

theorem total_cost {t : ℤ} (ok : J.Ready r) (tr : Trace R y Ls)
    (lb : 2*J.q.R ≤ J.excess y) (ub : J.excess y ≤ t) :
    ∑ i, costs J y i ≤ 3 * (t:ℚ) := by
  have bal : J.effect y = 0 := by rw [effect_eq,tr.best.1.1,sub_self]
  have eq (i) : J.weight i (y i) + J.weight i (J.x i) =
      J.reduced i (y i) + 4 * J.q.loss i := by
    simp only [weight,reduced,contrib_self]
    simp
    ring
  have b : ∑ i, (J.weight i (y i) + J.weight i (J.x i)) ≤ 3*t := by
    simp_rw [eq]
    rw [sum_add_distrib,← expense,expense_eq bal,← Finset.mul_sum,ok.quoted.budget]
    omega
  unfold costs
  exact_mod_cast b

def rate (A : Atlas J.n G) (R : J.Roots E) (y : J.Word)
    (Ls : List (SimpleCycle R.graph)) (b : ℚ) (i : Fin J.s) :=
  1/b * costs J y i + part R (arcs Ls) (paid A R) i

omit [Fintype G] in
theorem part_nn (good : A.Good R H b P M B) (i) :
    0 ≤ part R (arcs Ls) (paid A R) i :=
  tally_nn _ _ fun _ ↦ by split; exact paid_nn good _; exact le_rfl

omit [Fintype G] in
theorem rate_nn (ok : J.Ready r) (good : A.Good R H b P M B) (bp : 0 < b) (i) :
    0 ≤ rate A R y Ls b i :=
  add_nonneg (mul_nonneg (by positivity) (costs_nn ok i)) (part_nn good i)

def cap (g U C P N : ℕ) := 32*N*(3*U*C+4*g*P)

theorem total_rate {t : ℤ} {U C : ℕ} (ok : J.Ready r) (tr : Trace R y Ls)
    (pos : 0 < t) (u : 0 < U) (c : 0 < C)
    (lb : 2*J.q.R ≤ J.excess y) (ub : J.excess y ≤ t)
    (good : A.Good R H ((t:ℚ)/U/C) P M B) :
    ∑ i, rate A R y Ls ((t:ℚ)/U/C) i ≤ 3*(U:ℚ)*C + 4*Fintype.card G*P := by
  unfold rate
  rw [sum_add_distrib,← Finset.mul_sum,part_sum]
  have w := mul_le_mul_of_nonneg_left (total_cost ok tr lb ub)
    (by positivity : 0 ≤ 1/((t:ℚ)/U/C))
  rw [cancel pos u c] at w
  exact add_le_add w (paid_all good tr)

def heavy (N : ℕ) (z : Fin J.s → ℚ) := univ.filter fun i ↦ 1 ≤ 32 * (N:ℚ) * z i

omit [AddCommGroup G] [Fintype G] in
theorem heavy_card {N g U C : ℕ} {z : Fin J.s → ℚ}
    (nn : ∀ i, 0 ≤ z i) (sum : ∑ i, z i ≤ 3*(U:ℚ)*C + 4*g*P) :
    (heavy (J := J) N z).card ≤ cap g U C P N := by
  let S := heavy (J := J) N z
  have h : (S.card : ℚ) ≤ 32*N*(3*(U:ℚ)*C + 4*g*P) := by
    calc
      _ = ∑ _i ∈ S, (1 : ℚ) := by simp
      _ ≤ ∑ i ∈ S, 32 * (N:ℚ) * z i := sum_le_sum fun _ h ↦ (mem_filter.mp h).2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ nn i).trans sum)
          (by positivity)
  unfold cap
  exact_mod_cast h

omit [Fintype G] in
theorem light {N : ℕ} (ok : J.Ready r) (good : A.Good R H b P M B)
    (bp : 0 < b) (n : 0 < N) (i)
    (h : i ∉ heavy (J := J) N (rate A R y Ls b)) :
    (J.weight i (y i) : ℚ) ≤ (b/32)/N ∧ (J.weight i (J.x i) : ℚ) ≤ (b/32)/N ∧
    part R (arcs Ls) (paid A R) i < 1/16 := by
  have lt : 32*(N:ℚ)*rate A R y Ls b i < 1 :=
    lt_of_not_ge fun e ↦ h (mem_filter.mpr ⟨mem_univ _,e⟩)
  have np : 1 ≤ (N:ℚ) := by exact_mod_cast n
  have lp : 0 < 32 * (N:ℚ) := by positivity
  have a := part_nn (Ls := Ls) good i
  have f := costs_nn (y := y) ok i
  have amount : costs J y i ≤ (b/32)/N := by
    have le : 32*(N:ℚ)*(1/b * costs J y i) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right a) lp.le).trans lt.le
    field_simp at le ⊢
    linarith
  have w : 0 ≤ (J.weight i (y i):ℚ) := by exact_mod_cast weight_nonneg ok i _
  have z : 0 ≤ (J.weight i (J.x i):ℚ) := by exact_mod_cast weight_nonneg ok i _
  refine ⟨(le_add_of_nonneg_right z).trans amount,(le_add_of_nonneg_left w).trans amount,?_⟩
  have small := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ 1/b) f)) lp.le).trans_lt lt
  nlinarith

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths
