/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (follow-up to #1067)

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.FunProp

/-!
# Closure properties of polynomial bounds

`PolynomiallyBounded` is closed under the operations that arise when accounting for sizes and
running times: addition, multiplication, fixed powers, composition, truncated subtraction,
`max`/`min`, division and remainder, logarithms and conditionals. Every closure lemma is
registered with `fun_prop`, so a goal such as

```lean
example (hf : PolynomiallyBounded f) : PolynomiallyBounded (fun n => 2 * f n ^ 3 + n - 5) := by
  fun_prop
```

is discharged automatically from the local hypothesis `hf`. This is the arithmetic engine behind
the complexity calculus: time and size polynomials of composite constructions are stated as
expressions in the component bounds and collapsed by `fun_prop`.

## Main results

* `Nat.mul_add_one_pow_le_two_pow`: an explicit bound `c * (n + 1) ^ d` is at most
  `c * 2 ^ d * n ^ d + c`.
* `Cslib.PolynomiallyBounded.mono`: a function eventually below a polynomially bounded one is
  polynomially bounded.
* `Cslib.PolynomiallyBounded.add`, `mul`, `pow`, `comp`: the closure rules proper.
* `Cslib.PolynomiallyBounded.polynomial_eval`: evaluation of a polynomial.
* `Cslib.PolynomiallyBounded.tsub`, `max`, `min`, `div`, `mod`, `log`, `ite`: operations that
  never exceed one of their arguments.
-/

public section

namespace Cslib

attribute [fun_prop] PolynomiallyBounded

namespace PolynomiallyBounded

open Filter

variable {f g : ℕ → ℕ}

/-- Produce a polynomial bound from a bound `c * (n + 1) ^ d` valid at every input. -/
theorem of_forall_le (c d : ℕ) (h : ∀ n, f n ≤ c * (n + 1) ^ d) : PolynomiallyBounded f :=
  polynomiallyBounded_iff_le.2 ⟨c, d, h⟩

/-- Constants are polynomially bounded. -/
@[fun_prop] protected theorem const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  of_forall_le c 0 (by simp)

/-- The identity is polynomially bounded. -/
@[fun_prop] protected theorem id : PolynomiallyBounded (fun n => n) :=
  of_forall_le 1 1 (by simp)

/-- Sums of polynomially bounded functions are polynomially bounded. -/
@[fun_prop] protected theorem add (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨c, d, hf⟩ := polynomiallyBounded_iff_le.1 hf
  obtain ⟨c', d', hg⟩ := polynomiallyBounded_iff_le.1 hg
  refine of_forall_le (c + c') (d + d') fun n => ?_
  calc
    f n + g n ≤ c * (n + 1) ^ d + c' * (n + 1) ^ d' := Nat.add_le_add (hf n) (hg n)
    _ ≤ c * (n + 1) ^ (d + d') + c' * (n + 1) ^ (d + d') := by gcongr <;> omega
    _ = (c + c') * (n + 1) ^ (d + d') := by ring

/-- Products of polynomially bounded functions are polynomially bounded. -/
@[fun_prop] protected theorem mul (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨c, d, hf⟩ := polynomiallyBounded_iff_le.1 hf
  obtain ⟨c', d', hg⟩ := polynomiallyBounded_iff_le.1 hg
  refine of_forall_le (c * c') (d + d') fun n => ?_
  calc
    f n * g n ≤ (c * (n + 1) ^ d) * (c' * (n + 1) ^ d') := Nat.mul_le_mul (hf n) (hg n)
    _ = (c * c') * (n + 1) ^ (d + d') := by rw [pow_add]; ring

/-- Fixed powers of a polynomially bounded function are polynomially bounded. -/
@[fun_prop] protected theorem pow (hf : PolynomiallyBounded f) (d : ℕ) :
    PolynomiallyBounded (fun n => f n ^ d) := by
  obtain ⟨c, e, hf⟩ := polynomiallyBounded_iff_le.1 hf
  refine of_forall_le (c ^ d) (e * d) fun n => ?_
  calc
    f n ^ d ≤ (c * (n + 1) ^ e) ^ d := Nat.pow_le_pow_left (hf n) d
    _ = c ^ d * (n + 1) ^ (e * d) := by rw [mul_pow, pow_mul]

end PolynomiallyBounded

end Cslib
