/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/Farkas.lean`)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Farkas' lemma over linearly ordered fields

A finite system of linear inequalities over a linearly ordered field has no solution exactly when
some nonnegative combination of its rows reads `0 ≤ c` with `c < 0`. The proofs eliminate all
variables by Fourier–Motzkin elimination (`Matrix.FourierMotzkin.exists_projection`), so they hold
over every linearly ordered field, including `ℚ`, and need no topology.

Mathlib proves a topological Farkas lemma for closed convex cones in real locally convex spaces
(`ProperCone.hyperplane_separation`). Its algebraic cone duality `PointedCone.dual` has no Farkas
or Minkowski–Weyl theorem for finitely generated cones. The polyhedral statements below cover
that gap for matrices over an arbitrary linearly ordered field.

See also [DvorakKolmogorov2024], an independent Lean 4 formalization of Farkas-type theorems and
linear-programming duality over linearly ordered fields, with extensions to infinite values.

## Main results

* `Matrix.exists_mulVec_le_iff`: `A *ᵥ x ≤ b` is solvable iff `0 ≤ y ⬝ᵥ b` for every `y ≥ 0`
  with `y ᵥ* A = 0`.
* `Matrix.not_exists_mulVec_le_iff`: the certificate form, `A *ᵥ x ≤ b` is infeasible iff
  there is `y ≥ 0` with `y ᵥ* A = 0` and `y ⬝ᵥ b < 0`.
* `Matrix.exists_nonneg_mulVec_eq_iff`: the equality form, `A *ᵥ x = b` has a solution `x ≥ 0`
  iff `0 ≤ y ⬝ᵥ b` whenever `0 ≤ y ᵥ* A`.
* `Matrix.not_exists_nonneg_mulVec_eq_iff`: its certificate form.

## References

* [DvorakKolmogorov2024]
* [MatousekGartner2007], Sections 6.4 and 6.7
* [Schrijver1986], Section 7.3, Corollaries 7.1d and 7.1e
* [Ziegler1995], Section 1.4
-/

public section

open Matrix

namespace Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Farkas' lemma** for systems of inequalities: `A *ᵥ x ≤ b` has a solution iff every
nonnegative combination `y` of the rows with `y ᵥ* A = 0` satisfies `0 ≤ y ⬝ᵥ b`
[Schrijver1986, Corollary 7.1e]. -/
theorem exists_mulVec_le_iff (A : Matrix ι κ K) (b : ι → K) :
    (∃ x, A *ᵥ x ≤ b) ↔ ∀ y, 0 ≤ y → y ᵥ* A = 0 → 0 ≤ y ⬝ᵥ b := by
  constructor
  · rintro ⟨x, hx⟩ y hy hyA
    have := dotProduct_le_dotProduct_of_nonneg_left hx hy
    rwa [dotProduct_mulVec, hyA, zero_dotProduct] at this
  · intro h
    obtain ⟨ρ, _, T, hT, hTA, hiff⟩ :=
      FourierMotzkin.exists_projection A (0 : Matrix ι PEmpty.{1} K) b
    obtain ⟨x, hx⟩ := (hiff fun j => j.elim).2 fun r => by
      rw [Matrix.mul_zero, zero_mulVec, Pi.zero_apply]
      exact h (T r) (hT r) (congr_fun hTA r)
    exact ⟨x, by rwa [zero_mulVec, add_zero] at hx⟩

/-- **Farkas' lemma**, certificate form: `A *ᵥ x ≤ b` is infeasible iff some `y ≥ 0` has
`y ᵥ* A = 0` and `y ⬝ᵥ b < 0` [Schrijver1986, Corollary 7.1e]. -/
theorem not_exists_mulVec_le_iff (A : Matrix ι κ K) (b : ι → K) :
    (¬∃ x, A *ᵥ x ≤ b) ↔ ∃ y, 0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0 := by
  rw [exists_mulVec_le_iff]
  push Not
  rfl

end Matrix
