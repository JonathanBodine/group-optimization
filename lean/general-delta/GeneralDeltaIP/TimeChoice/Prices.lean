import GeneralDeltaChallenges.PathTimes
import GeneralDeltaIP.Assignment.Results

/-! # Price inequalities on the full vertex set

A sufficiently negative price handles vertices omitted from the
assignment problem. Any pointwise cheaper permutation is tight.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths

variable {I V U : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {n : ℕ}

theorem symmetricAssignment : SymmetricAssignment := @assignment

namespace Prices

variable {E : U → U → Prop} {A : Finset U} {c : U → U → ℤ}

theorem extend (sym : ∀ ⦃x y⦄, E x y → E y x) (sc : ∀ x y, c x y = c y x)
    (nn : ∀ x y, 0 ≤ c x y) (cov : Covers E A) :
    ∃ (σ : U → U) (u : U → ℤ), Set.BijOn σ A A ∧ (∀ x ∈ A, E x (σ x)) ∧
      (∀ ⦃x y⦄, E x y → u x + u y ≤ 2 * c x y) ∧
      (∀ x ∈ A, u x + u (σ x) = 2 * c x (σ x)) := by
  obtain ⟨σ,u,bij,step,bound,tight⟩ := assignment E A sym c sc cov
  obtain ⟨b,_,upper⟩ := (insert 0 (A.image u)).exists_max_image id (insert_nonempty ..)
  have pos : 0 ≤ b := upper _ (mem_insert_self ..)
  have ub (x) (hx : x ∈ A) : u x ≤ b := upper _ (mem_insert_of_mem (mem_image_of_mem u hx))
  refine ⟨σ,(fun x ↦ if x ∈ A then u x else -b),bij,step,?_,?_⟩
  · intro x y e
    have h := nn x y
    dsimp only
    split_ifs with hx hy hy
    · exact bound _ hx _ hy e
    · have := ub _ hx
      omega
    · have := ub _ hy
      omega
    omega
  intro x hx
  simp only [ite_eq_left hx, ite_eq_left (show σ x ∈ A from bij.mapsTo hx)]
  exact tight _ hx

theorem transfer {σ τ : U → U} {u : U → ℤ}
    (first : Set.BijOn σ A A) (second : Set.BijOn τ A A)
    (tight : ∀ x ∈ A, u x + u (σ x) = 2 * c x (σ x))
    (bound : ∀ x ∈ A, u x + u (τ x) ≤ 2 * c x (τ x))
    (cheaper : ∀ x ∈ A, c x (τ x) ≤ c x (σ x)) :
    ∀ x ∈ A, u x + u (τ x) = 2 * c x (τ x) := by
  apply (sum_eq_sum_iff_of_le bound).mp
  refine le_antisymm (sum_le_sum bound) ?_
  calc
    _ ≤ ∑ x ∈ A, 2 * c x (σ x) :=
      sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (cheaper x hx) (by decide)
    _ = ∑ x ∈ A, (u x + u (σ x)) := sum_congr rfl fun x hx ↦ (tight x hx).symm
    _ = _ := by rw [sum_add_distrib, Assignment.perm_sum first u, sum_add_distrib,
      Assignment.perm_sum second u]

end Prices

end GroupOptimization.GeneralDeltaIP.Flow
