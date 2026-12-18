module

public import GroupOptimization.Positive.Trimming
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The polynomial transversal test

Paper I, Lemma 4.2. Use actual multivariate polynomials in the absence
variables. No restriction to multilinear polynomials is necessary. The
alternating sum pairs a subfamily with the subfamily obtained by adding
a fixed uncovered member, so the argument works over any nontrivial
commutative ring.
-/

@[expose] public section

namespace GroupOptimization.Positive.Local

open Finset MvPolynomial

variable {V K : Type*} [DecidableEq V] [CommRing K]
variable {R : Finset (Finset V)} {P : MvPolynomial V K}

def absent (X : Finset V) (v : V) : K := if v ∈ X then 0 else 1

private theorem cancel {A : Finset V} (ha : A ∈ R) (f : Finset V → K)
    (hf : ∀ X, f (A ∪ X) = f X) :
    ∑ s ∈ R.powerset, (-1 : K)^s.card * f (cover s) = 0 := by
  rw [← insert_erase ha, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  apply sum_eq_zero
  intro s hs
  have hn : A ∉ s := fun h ↦ notMem_erase A R (mem_powerset.mp hs h)
  rw [card_insert_of_notMem hn, show cover (insert A s) = A ∪ cover s from biUnion_insert, hf,
    pow_succ, mul_neg_one, neg_mul, add_neg_cancel]

theorem Hard.eval_sum (h : Hard R P.totalDegree) :
    ∑ s ∈ R.powerset, (-1 : K)^s.card * eval (absent (cover s)) P = 0 := by
  simp only [eval_eq, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a ha
  have hs : a.support.card ≤ P.totalDegree := by
    refine le_trans ?_ (le_totalDegree ha)
    calc
      _ = ∑ _i ∈ a.support, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  obtain ⟨A, hA, hd⟩ := h a.support hs
  refine cancel hA (fun X ↦ P.coeff a * ∏ i ∈ a.support, absent X i ^ a i) ?_
  intro X
  apply congrArg (P.coeff a * ·)
  apply prod_congr rfl
  intro i hi
  have hv := disjoint_right.mp hd hi
  simp [absent, hv]

/-- Lemma 4.2, allowing any nonzero constant at the empty set. -/
theorem polynomial_transversal (h0 : eval (absent ∅) P ≠ 0)
    (h : ∀ s ⊆ R, s.Nonempty → eval (absent (cover s)) P = 0) :
    ∃ A : Finset V, A.card ≤ P.totalDegree ∧ ∀ X ∈ R, (X ∩ A).Nonempty := by
  by_contra! hn
  have hard : Hard R P.totalDegree := by
    intro A ha
    obtain ⟨X, hx, hempty⟩ := hn A ha
    exact ⟨X, hx, disjoint_iff_inter_eq_empty.mpr (by simpa using hempty)⟩
  have he := Hard.eval_sum (P := P) hard
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset R))] at he
  · exact h0 (by simpa [cover] using he)
  · intro s hs hs'
    rw [h s (mem_powerset.mp hs) (nonempty_iff_ne_empty.mpr hs'), mul_zero]

end GroupOptimization.Positive.Local
