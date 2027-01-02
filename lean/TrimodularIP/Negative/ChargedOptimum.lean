import TrimodularIP.Negative.Auxiliary

/-! # The two auxiliary optima in Step 2 of Lemma 9.2

A variable is allocated to every positive circuit. Its weight vanishes
unless the circuit is charged. Dual rows may have either sign.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {h : ι → ℤ} {x y z a b : ι → ℝ}
variable [Fintype (Dir V)] {w : Dir V → ℝ}

structure Primal (h : ι → ℤ) (x y z : ι → ℝ) (w : Dir V → ℝ) : Prop where
  left : y ∈ V
  right : z ∈ V
  nn_left : 0 ≤ y
  nn_right : 0 ≤ z
  weight : 0 ≤ w
  charged : ∀ q, 0 < w q → live h q
  full : y + z + load w = x

structure DualPrice (V : Submodule ℝ (ι → ℝ)) (h : ι → ℤ) (b : ι → ℝ) : Prop where
  dominates : ∀ v ∈ V, 0 ≤ v → |pay h v| ≤ b ⬝ᵥ v
  cover : Covers V 3 h b 30

theorem Primal.weak (hp : Primal h x y z w) (hd : DualPrice V h b) :
    pay h (y-z) + 30 * ∑ q, w q ≤ b ⬝ᵥ x := by
  have hy := le_trans (le_abs_self _) (hd.dominates y hp.left hp.nn_left)
  have hz := le_trans (neg_le_abs _) (hd.dominates z hp.right hp.nn_right)
  rw [map_sub, ← hp.full, dotProduct_add, dotProduct_add]
  exact add_le_add (by linarith) (pay_charged hp.weight hp.charged hd.cover)

/-- Complementary slackness on each charged circuit of positive weight. -/
theorem charged_equality (hn : 0 ≤ w) (hl : ∀ q, 0 < w q → live h q)
    (hc : Covers V 3 h b 30) (he : b ⬝ᵥ load w = 30 * ∑ q, w q)
    (q : Dir V) (hq : 0 < w q) : b ⬝ᵥ realVec q.vec = 30 := by
  have gap : ∑ r, w r * (b ⬝ᵥ realVec r.vec - 30) = 0 := by
    rw [load_dot] at he
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, he, mul_comm (30:ℝ), sub_self]
  have nn (r : Dir V) (_ : r ∈ univ) : 0 ≤ w r * (b ⬝ᵥ realVec r.vec - 30) := by
    rcases (show 0 ≤ w r from hn r).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]
    exact mul_nonneg hz.le (sub_nonneg.mpr (hc _ r.circ r.nn (hl r hz)))
  have hz := (sum_eq_zero_iff_of_nonneg nn).mp gap q (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hq.ne')

/-- A primal and an unrestricted dual optimum, with exact complementary
slackness and the signed split. The primal equality uses all of x. -/
theorem auxiliary_optima (hv : UnitSpace V) (hb : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3)
    (hx : x ∈ V) (hn : 0 ≤ x) :
    ∃ (y z a b : ι → ℝ) (w : Dir V → ℝ),
      SignedSplit V (realVec h) x y z a b ∧ Primal h x y z w ∧ DualPrice V h b ∧
      Fits x w ∧ (∀ q, 0 < w q → b ⬝ᵥ realVec q.vec = 30) ∧
      pay h (y-z) + 30 * ∑ q, w q = b ⬝ᵥ x ∧
      exteriorCost b x y z ≤ 30 * ∑ q, w q := by
  obtain ⟨y,z,a,b,w,hs,hc,hw,hl,he,full,hext⟩ := auxiliary hv hb hx hn
  refine ⟨y,z,a,b,w,hs,⟨hs.y_mem,hs.z_mem,hs.y_nonneg,hs.z_nonneg,hw.nn,hl,full⟩,
    ⟨?_,hc⟩,hw,charged_equality hw.nn hl hc he,?_,hext⟩
  · intro v hm hp
    change |realVec h ⬝ᵥ v| ≤ b ⬝ᵥ v
    rw [← hs.represents _ hm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ v i from hp i)]
    exact mul_le_mul_of_nonneg_right (hs.dominates _) (hp i)
  have hy : a ⬝ᵥ y = b ⬝ᵥ y := by
    apply sum_congr rfl
    intro i _
    by_cases hi : y i = 0
    · simp [hi]
    rw [hs.pos i hi]
  have hz : a ⬝ᵥ z = -(b ⬝ᵥ z) := by
    rw [← neg_dotProduct]
    apply sum_congr rfl
    intro i _
    by_cases hi : z i = 0
    · simp [hi]
    rw [hs.neg i hi,Pi.neg_apply]
  rw [map_sub,← full,dotProduct_add,dotProduct_add,he]
  change realVec h ⬝ᵥ y - realVec h ⬝ᵥ z + _ = _
  rw [← hs.represents _ hs.y_mem,← hs.represents _ hs.z_mem,hy,hz,sub_neg_eq_add]

end GroupOptimization.TrimodularIP.Negative
