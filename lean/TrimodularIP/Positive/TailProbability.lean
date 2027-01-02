import TrimodularIP.Positive.Sampling

/-!
# Independent draws in §10, Steps 2 and 3

Normalize the mass at the sites in I. For an ordered triple, first
charge all outcomes with a bad first pair, then bound the mass of bad
third sites conditional on each good pair, allowing for both collisions.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Positive

open Finset
open scoped Classical

variable {ι τ : Type} [Fintype τ] {w : τ → ℝ} {B : Finset τ} {f : τ → ι}
  {I : Finset ι} {a b : ℝ} {P : ι → ι → Prop} {Q : ι → ι → ι → Prop}

def siteProb (w : τ → ℝ) (B : Finset τ) (f : τ → ι) (I : Finset ι) (i : I) : ℝ :=
  mass w B f {i.val} / mass w B f I

theorem mass_singletons (w : τ → ℝ) (B : Finset τ) (f : τ → ι) (J : Finset ι) :
    ∑ i ∈ J, mass w B f {i} = mass w B f J := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases ht : t ∈ B
  · simp [ht]
  simp [ht]

namespace Tails

variable (h : Tails w B f I P Q a b) (hw : 0 < mass w B f I)
include h hw

theorem prob_nonneg (i : I) : 0 ≤ siteProb w B f I i :=
  div_nonneg (mass_nonneg h.nonneg _ _ _) hw.le

omit h hw in
theorem prob_sum (_h : Tails w B f I P Q a b) (hw : 0 < mass w B f I) :
    ∑ i : I, siteProb w B f I i = 1 := by
  have he := mass_singletons w B f I
  rw [Finset.sum_subtype I (p := fun i ↦ i ∈ I) (fun _ ↦ Iff.rfl)] at he
  unfold siteProb
  rw [← sum_div,he,div_self hw.ne']

omit h in
theorem prob_tail (R : ι → Prop) [DecidablePred R] (c : ℝ) (hc : 0 ≤ c)
    (ht : mass w B f (I.filter (fun j ↦ ¬ R j)) ≤ a) :
    (∑ j : I, if R j.val then 0 else c * siteProb w B f I j) ≤ c * (a / mass w B f I) := by
  have he := mass_singletons w B f (I.filter (fun j ↦ ¬ R j))
  rw [sum_filter,Finset.sum_subtype I (p := fun i ↦ i ∈ I) (fun _ ↦ Iff.rfl)] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hw.le) hc)
  rw [← he,sum_div,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hj : R j.val <;> simp [hj,siteProb]

theorem pair_probability :
    (∑ p : I, ∑ j : I, if p ≠ j ∧ P p.val j.val then 0 else
      siteProb w B f I p * siteProb w B f I j) ≤ (1+a) / mass w B f I := by
  have hsum := congrArg (fun x : ℝ ↦ x * ((1+a) / mass w B f I)) (h.prob_sum hw)
  rw [one_mul,sum_mul] at hsum
  rw [← hsum]
  refine sum_le_sum fun p _ ↦ ?_
  let J := I.filter fun j ↦ j ≠ p.val ∧ ¬ P p.val j
  have hj : mass w B f J ≤ a := h.two _ p.property J (filter_subset _ _)
    (fun e ↦ (mem_filter.mp e).2.1 rfl) (fun _ e ↦ (mem_filter.mp e).2.2)
  have hu : mass w B f (I.filter fun j ↦ ¬ (p.val ≠ j ∧ P p.val j)) ≤ 1+a := by
    refine le_trans (mass_mono h.nonneg ?_) ((mass_union h.nonneg {p.val} J).trans
      (add_le_add (h.one _) hj))
    intro j
    simp only [J,mem_filter,mem_union,mem_singleton]
    grind
  simpa only [Ne,Subtype.ext_iff] using
    prob_tail hw (fun j ↦ p.val ≠ j ∧ P p.val j) _ (h.prob_nonneg hw p) hu

theorem third_probability (hb : 0 ≤ b) (p j : I) :
    (∑ k : I, if p ≠ j ∧ p ≠ k ∧ j ≠ k ∧ Q p.val j.val k.val then 0 else
      siteProb w B f I p * siteProb w B f I j * siteProb w B f I k) ≤
    (if p ≠ j ∧ P p.val j.val then 0 else siteProb w B f I p * siteProb w B f I j) +
      siteProb w B f I p * siteProb w B f I j * ((2+b) / mass w B f I) := by
  have hc := mul_nonneg (h.prob_nonneg hw p) (h.prob_nonneg hw j)
  split
  · rename_i hp
    rw [zero_add]
    have hn : p.val ≠ j.val := fun e ↦ hp.1 (Subtype.ext e)
    let J := I.filter fun k ↦ k ≠ p.val ∧ k ≠ j.val ∧ ¬ Q p.val j.val k
    have hj : mass w B f J ≤ b := h.three _ p.property _ j.property hn hp.2 J
      (filter_subset _ _) (fun e ↦ (mem_filter.mp e).2.1 rfl)
      (fun e ↦ (mem_filter.mp e).2.2.1 rfl) (fun _ e ↦ (mem_filter.mp e).2.2.2)
    let R := fun k ↦ p.val ≠ k ∧ j.val ≠ k ∧ Q p.val j.val k
    have hu : mass w B f (I.filter fun k ↦ ¬ R k) ≤ 2+b := by
      have ht := (mass_union (B := B) (f := f) h.nonneg {p.val} {j.val}).trans
        (add_le_add (h.one _) (h.one _))
      norm_num at ht
      refine le_trans (mass_mono h.nonneg ?_) ((mass_union h.nonneg _ J).trans
        (add_le_add ht hj))
      intro k
      simp only [R,J,mem_filter,mem_union]
      grind
    simpa only [hp.1,true_and,R,Ne,Subtype.ext_iff,hn,not_false_eq_true] using
      prob_tail hw R _ hc hu
  · refine le_trans (b := ∑ k : I,
        siteProb w B f I p * siteProb w B f I j * siteProb w B f I k) ?_ ?_
    · apply sum_le_sum
      intro k _
      split
      · exact mul_nonneg hc (h.prob_nonneg hw k)
      exact le_rfl
    rw [← mul_sum,h.prob_sum hw,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hc (div_nonneg (by positivity) hw.le))

theorem triple_probability (hb : 0 ≤ b) :
    (∑ p : I, ∑ j : I, ∑ k : I, if p ≠ j ∧ p ≠ k ∧ j ≠ k ∧ Q p.val j.val k.val then 0 else
      siteProb w B f I p * siteProb w B f I j * siteProb w B f I k) ≤
        (3+a+b) / mass w B f I := by
  refine le_trans (sum_le_sum fun p _ ↦ sum_le_sum fun j _ ↦ h.third_probability hw hb p j) ?_
  simp only [sum_add_distrib,← sum_mul,← mul_sum,h.prob_sum hw,one_mul,mul_one]
  refine (add_le_add (h.pair_probability hw) le_rfl).trans_eq ?_
  ring

end Tails
end GroupOptimization.TrimodularIP.Positive
