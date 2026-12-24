import TrimodularIP.Negative.Induction
import TrimodularIP.Negative.ChargedOptimum
import TrimodularIP.Negative.Averaging

/-!
# A low-cost integral cover from the signed split

The main proof uses the distribution of signed vertices and Markov's
inequality in Step 2 of Lemma 9.2. Minimizing one scalar cost by integral
box duality gives an alternative proof of the same weight estimate.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
variable {P Q h : ι → ℤ} {B C : ℝ}

variable [Fintype (Dir V)] {w : Dir V → ℝ}

theorem markov (hw : Fits x w) (hl : ∀ q, 0 < w q → live h q)
    (hsmall : Small V h x 30 C) (hr : Rep V h P Q)
    (hc : pay P (load w) + pay Q (load w) ≤ 30 * ∑ q, w q) :
    ∑ q, w q ≤ 2*C := by
  let p := fun q : Dir V ↦ min (P ⬝ᵥ q.vec) (Q ⬝ᵥ q.vec) ≤ 30
  have hcut : ∑ q, cut w p q ≤ C := hsmall P Q hr _ (hw.cut p) (fun q hq ↦
    ⟨hl q (cut_pos.mp hq).1, by simpa [p] using (cut_pos.mp hq).2⟩)
  have hsum : 60 * ∑ q, w q ≤ 60 * ∑ q, cut w p q + (pay P (load w) + pay Q (load w)) := by
    rw [load_eval,load_eval,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro q _
    have hn : 0 ≤ w q := hw.nn q
    by_cases hp : p q
    · rw [cut,ite_eq_left hp]
      exact le_add_of_nonneg_right (add_nonneg
        (mul_nonneg hn (pay_nn hr.left q.pos)) (mul_nonneg hn (pay_nn hr.right q.pos)))
    rw [cut,ite_eq_right hp,mul_zero,zero_add,← mul_add,pay_cast,pay_cast,mul_comm]
    apply mul_le_mul_of_nonneg_left _ hn
    unfold p at hp
    exact_mod_cast (show 60 ≤ P ⬝ᵥ q.vec + Q ⬝ᵥ q.vec by omega)
  linarith

/-- Deterministic replacement for averaging a sign-compatible vertex. -/
theorem split_weight (hv : UnitSpace V) (hw : Fits x w) (hl : ∀ q, 0 < w q → live h q)
    (hsmall : Small V h x 30 C) {y z a b : ι → ℝ}
    (hs : SignedSplit V (realVec h) x y z a b)
    (hc : b ⬝ᵥ load w ≤ 30 * ∑ q, w q) : ∑ q, w q ≤ 2*C := by
  obtain ⟨_,k,_,_,_,he,_,_,_,hmin⟩ :=
    integralBoxDuality hv (integral_row V h) (load_nn hw.nn)
  obtain ⟨P,Q,hP,hQ,hd,hcost⟩ := parts k
  have hr : Rep V h P Q := ⟨hP,hQ,Or.inl fun t ht ↦ (hd t).trans (he t ht)⟩
  apply markov hw hl hsmall hr
  rw [hcost]
  apply le_trans (hmin a hs.represents)
  apply le_trans _ hc
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hs.dominates i) (load_nn hw.nn i)

/-- A single signed vertex retains at least half the mass on rays
of absolute price at most 60. The smaller position count there is ≤ 30. -/
theorem split_weight_by_law (hv : UnitSpace V) (hw : Fits x w) (hl : ∀ q, 0 < w q → live h q)
    (hsmall : Small V h x 30 C) {y z a b : ι → ℝ}
    (hs : SignedSplit V (realVec h) x y z a b)
    (hc : ∀ q, 0 < w q → b ⬝ᵥ realVec q.vec = 30) : ∑ q, w q ≤ 2*C := by
  have ha : IntegralOn V a := by
    intro q hq
    rw [hs.represents _ hq]
    exact integral_row V h q hq
  obtain ⟨τ,f,⟨L⟩⟩ := representative_law hv ha
  obtain ⟨t,_,ht⟩ := L.half hw.nn hs.dominates hc
  obtain ⟨P,Q,hP,hQ,hd,hcost⟩ := parts (L.r t)
  have hr : Rep V h P Q := by
    refine ⟨hP,hQ,.inl fun v hv ↦ ?_⟩
    exact (hd v).trans (((L.vertex t).1.2 v hv).trans (hs.represents v hv))
  suffices ∑ q, cut w (L.kept t) q ≤ C by linarith only [ht,this]
  apply hsmall P Q hr _ (hw.cut _)
  intro q hq
  obtain ⟨hwq,hk⟩ := cut_pos.mp hq
  refine ⟨hl q hwq,?_⟩
  unfold RepresentativeLaw.kept at hk
  rw [← hcost,pay_cast,pay_cast] at hk
  have hu : P ⬝ᵥ q.vec + Q ⬝ᵥ q.vec ≤ 60 := by exact_mod_cast hk
  change min (P ⬝ᵥ q.vec) (Q ⬝ᵥ q.vec) ≤ ((30:ℕ) : ℤ)
  omega

/-- Apply Proposition 4.1 and interpret the absolute row as a price. -/
theorem cover (hsplit : RepresentativeFromSplit) (hv : UnitSpace V)
    (hb : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3) (hx : x ∈ V) (hn : 0 ≤ x)
    (hsmall : Small V h x 30 C) :
    ∃ b : ι → ℝ, 0 ≤ b ∧ b ⬝ᵥ x ≤ 2340 * C ∧ Covers V 3 h b 1 := by
  obtain ⟨y,z,a,b,w,hs,hp,hd,hw,hc,_,he⟩ := auxiliary_optima hv hb hx hn
  have hM := split_weight_by_law hv hw hp.charged hsmall hs hc
  obtain ⟨k,hk,hcost⟩ := hsplit hv (Or.inr rfl) hb hx hn hs hd.cover he
  refine ⟨fun i ↦ |realVec k i|,fun i ↦ abs_nonneg _,?_,?_⟩
  · change cost (realVec k) x ≤ _
    linarith
  intro q hq hp hu
  have hnd : ¬ (3:ℤ) ∣ h ⬝ᵥ q := hu
  have heq := hk q hq.elementary.mem
  rw [Int.modEq_iff_dvd] at heq
  norm_num at heq
  have hne : k ⬝ᵥ q ≠ 0 := by omega
  have h1 : (1:ℝ) ≤ |realVec k ⬝ᵥ realVec q| := by
    rw [realVec_dot]
    exact_mod_cast (show 1 ≤ |k ⬝ᵥ q| from Int.add_one_le_of_lt (abs_pos.mpr hne))
  apply le_trans h1
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (show 0 ≤ realVec q i from cast_nn hp i)]

end GroupOptimization.TrimodularIP.Negative
