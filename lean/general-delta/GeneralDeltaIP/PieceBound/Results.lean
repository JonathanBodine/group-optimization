import GeneralDeltaIP.PieceBound.Degree

/-! # Charge and incidence bounds for balanced pieces

Count the balanced blocks of each partition by the packing limit.
For the mass deficit all coordinates can be cancelled together. For
incidence, reserve one coordinate for the final cancellation.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset

namespace PieceBound

variable {I V : Type} [Fintype I] [DecidableEq I] {w : I → V → ℤ}
    {A : Finset (Finset I)} {c : ℕ}

theorem estimate (lim : Limited w c) (parts : Blocks A) (zero : ∀ X ∈ A, ∑ i ∈ X, w i = 0)
    (τ : I → ℤ) (K : ℤ) (pos : 0 ≤ K) (small : ∀ X ∈ A, ∑ i ∈ X, τ i ≤ K) :
    ∑ i, τ i ≤ K * (c : ℤ) := by
  have count := lim A (fun X hx ↦ ⟨parts.nonempty _ hx, zero _ hx⟩)
    (fun _ hx _ hy ne ↦ parts.disjoint hx hy ne)
  rw [← parts.total τ]
  refine (sum_le_sum small).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast count) pos

end PieceBound

theorem pieceBound : PieceBound := by
  classical
  intro I V _ _ w c small zero lim
  constructor
  · let τ i := 2 - mass (w i)
    obtain ⟨A, parts, ok, _, vanish⟩ := PieceBound.condense w τ univ 2
      (fun i ↦ by simp [τ, mass]) zero
    have bal (X) (hx : X ∈ A) : ∑ i ∈ X, w i = 0 :=
      funext fun v ↦ vanish X hx v (mem_univ v)
    refine PieceBound.estimate lim parts bal τ 2 (by decide) ?_
    intro X hx
    rcases ok X hx with bound | bound
    · rw [bal X hx] at bound
      simpa using bound
    exact bound.1
  intro v
  obtain ⟨A, parts, bal, bound⟩ := PieceBound.degree_blocks small zero v
  exact PieceBound.estimate lim parts bal (fun i ↦ |w i v|) 6 (by decide) bound

end GroupOptimization.GeneralDeltaIP.Flow
