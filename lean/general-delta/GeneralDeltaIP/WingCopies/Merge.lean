import GeneralDeltaChallenges.Wings

/-! # Adding coordinates of repeated columns

Summing along each fiber commutes with matrix evaluation and with
taking the portion owned by a given block. Empty fibers contribute zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.WingCopies

open Finset Matrix
open scoped Classical

variable {I : Type} {N n h : ℕ} {π : Fin n → Fin N}

def merge {R : Type} [AddCommMonoid R] (π : Fin n → Fin N) (x : Fin n → R)
    (j : Fin N) : R := ∑ i, if π i = j then x i else 0

theorem reading {R : Type} [Semiring R] (A : Matrix (Fin h) (Fin N) R)
    (π : Fin n → Fin N) (x : Fin n → R) :
    A.submatrix id π *ᵥ x = A *ᵥ merge π x := by
  funext i
  simp only [mulVec, dotProduct, merge, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun j k ↦ A i j * (if π k = j then x k else 0))]
  simp [mul_ite]

theorem part {owner : Fin N → I} {b : I} {x : Fin n → ℤ}
    (hx : Part (owner ∘ π) b x) : Part owner b (merge π x) := by
  intro j hj
  apply sum_eq_zero
  intro i _
  split
  · next eq => exact hx i (by simp [eq, hj])
  · rfl

theorem portion_merge (owner : Fin N → I) (b : I) (π : Fin n → Fin N) (x : Fin n → ℤ) :
    merge π (portion (owner ∘ π) b x) = portion owner b (merge π x) := by
  funext j
  by_cases hj : owner j = b
  · rw [portion, ite_eq_left hj]
    apply sum_congr rfl
    intro i _
    by_cases eq : π i = j <;> simp [portion, eq, hj]
  rw [portion, ite_eq_right hj]
  apply sum_eq_zero
  intro i _
  by_cases eq : π i = j <;> simp [portion, eq, hj]

variable {z : Fin n → ℤ}

/-- Each nonzero merged entry has a nonzero contributing copy. -/
theorem source {j} (ne : merge π z j ≠ 0) : ∃ i, π i = j ∧ z i ≠ 0 := by
  by_contra! vanish
  apply ne
  apply sum_eq_zero
  intro i _
  by_cases eq : π i = j
  · simp [eq, vanish i eq]
  simp [eq]

/-- On an injectively labelled support, every active entry is unchanged. -/
theorem at_copy (inj : Set.InjOn π (Function.support z)) {i} (hi : z i ≠ 0) :
    merge π z (π i) = z i := by
  unfold merge
  rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left rfl]
  intro j _ ne
  by_cases hj : z j = 0
  · simp [hj]
  exact ite_eq_right (fun eq ↦ ne (inj hj hi eq))

end GroupOptimization.GeneralDeltaIP.Flow.WingCopies
