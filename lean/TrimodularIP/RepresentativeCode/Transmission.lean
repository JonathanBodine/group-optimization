import TrimodularIP.RepresentativeCode.Propagation

/-! # Messages through two-term sign equations in Lemma 4.6 -/

namespace GroupOptimization.TrimodularIP.RepresentativeCode.Propagation

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {M : Mat ℤ m n} {σ : Fin n → ℤ}

/-- A reached neighbor contributes exactly the relative sign. -/
theorem message (h : SignedSolution M σ) (ht : TwoTerms M)
    {B : Mat ℤ n n} {a b j : Fin n} {r : Fin m}
    (ha : M r a ≠ 0) (hb : M r b ≠ 0) (hz : B a j = 0)
    (hr : B b j ≠ 0) (he : B b j = σ b * σ j) :
    -(M r a * (M * B) r j) = σ a * σ j := by
  have hn : a ≠ b := by rintro rfl; exact hr hz
  obtain ⟨u,v,_,hu,hv,off⟩ := (ht r).resolve_left (fun e ↦ ha (e a))
  have ea : a = u ∨ a = v := or_iff_not_imp_left.mpr fun e ↦
    by_contra fun e' ↦ ha (off a e e')
  have eb : b = u ∨ b = v := or_iff_not_imp_left.mpr fun e ↦
    by_contra fun e' ↦ hb (off b e e')
  have hs : IsSign (M r a) := ea.elim (fun e ↦ e.symm ▸ hu) (fun e ↦ e.symm ▸ hv)
  have split (i) (hi : i ≠ a) (hi' : i ≠ b) : M r i = 0 := by
    apply off <;> grind
  have eq := congrFun h.2 r
  rw [two_sum hn split, Pi.zero_apply] at eq
  have hm : (M * B) r j = M r a * B a j + M r b * B b j :=
    two_sum hn split (fun i ↦ B i j)
  rw [hm,hz,mul_zero,zero_add,he,← mul_assoc (M r b),
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact eq : M r b * σ b + M r a * σ a = 0),
    neg_mul,mul_neg,neg_neg,← mul_assoc,← mul_assoc,hs.sq,one_mul]

/-- After scaling by the target sign, messages are nonnegative.
A zero sum precludes every reached neighbor. -/
theorem messages (h : SignedSolution M σ) (ht : TwoTerms M)
    {B : Mat ℤ n n} {a j : Fin n} (hz : B a j = 0)
    (he : ∀ b, B b j ≠ 0 → B b j = σ b * σ j) :
    0 ≤ -(Mᵀ * (M * B)) a j * (σ a * σ j) ∧
    (-(Mᵀ * (M * B)) a j = 0 →
      ∀ r b, M r a ≠ 0 → M r b ≠ 0 → B b j = 0) := by
  let f := fun r ↦ -(M r a * (M * B) r j) * (σ a * σ j)
  have one (r b) (ha : M r a ≠ 0) (hb : M r b ≠ 0) (hr : B b j ≠ 0) : f r = 1 := by
    unfold f
    rw [message h ht ha hb hz hr (he b hr), ((h.1 a).mul (h.1 j)).sq]
  have nn (r) (_ : r ∈ univ) : 0 ≤ f r := by
    by_cases ha : M r a = 0
    · simp [f,ha]
    by_cases hr : ∃ b, M r b ≠ 0 ∧ B b j ≠ 0
    · obtain ⟨b,hb,hr⟩ := hr
      rw [one r b ha hb hr]
      decide
    push Not at hr
    have hm : (M * B) r j = 0 := by
      rw [Matrix.mul_apply]
      refine sum_eq_zero fun i _ ↦ ?_
      by_cases hi : M r i = 0
      · rw [hi,zero_mul]
      rw [hr i hi,mul_zero]
    simp [f,hm]
  have eq : -(Mᵀ * (M * B)) a j * (σ a * σ j) = ∑ r, f r := by
    simp only [Matrix.mul_apply,transpose_apply,← sum_neg_distrib,sum_mul,f]
  constructor
  · rw [eq]; exact sum_nonneg nn
  intro e r b ha hb
  by_contra hr
  rw [e,zero_mul] at eq
  exact zero_ne_one (((sum_eq_zero_iff_of_nonneg nn).mp eq.symm r (mem_univ r)).symm.trans
    (one r b ha hb hr))

theorem aligned (h : SignedSolution M σ) (ht : TwoTerms M) (k : ℕ) (i j : Fin n) :
    table M k i j ≠ 0 → table M k i j = σ i * σ j := by
  induction k generalizing i with
  | zero =>
    by_cases e : i = j
    · subst i; simp [table,(h.1 j).sq]
    simp [table,e]
  | succ k ih =>
    by_cases hz : table M k i j = 0
    · have hn := (messages h ht hz ih).1
      rw [table,step,of_apply,ite_eq_left hz]
      rcases (h.1 i).mul (h.1 j) with e|e <;> rw [e] at hn ⊢ <;>
        simp only [mul_one,mul_neg,neg_nonneg] at hn <;> unfold clip <;> split_ifs <;> omega
    rw [keep hz]
    exact fun _ ↦ ih i hz

theorem transmit (h : SignedSolution M σ) (ht : TwoTerms M) {r : Fin m} {a b j : Fin n}
    (ha : M r a ≠ 0) (hb : M r b ≠ 0) (k : ℕ) (hreach : table M k b j ≠ 0) :
    table M (k+1) a j ≠ 0 := by
  by_cases hz : table M k a j = 0
  · have hn := (messages h ht hz (fun i ↦ aligned h ht k i j)).2
    have ne : -(Mᵀ * (M * table M k)) a j ≠ 0 := fun e ↦ hreach (hn e r b ha hb)
    rw [table,step,of_apply,ite_eq_left hz,clip,ite_eq_right ne]
    split <;> decide
  rw [keep hz]
  exact hz

end GroupOptimization.TrimodularIP.RepresentativeCode.Propagation
