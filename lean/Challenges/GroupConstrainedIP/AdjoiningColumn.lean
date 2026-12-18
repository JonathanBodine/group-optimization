module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.InequalityData
public import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# Theorem 15.1. Adjoining a column
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

variable {p n : ℕ}

/-- Data for Theorem 15.1. L contains the original labels γ and target r.
Fₜ, γₜ and cₜ describe the appended variable. Its cost is the sole entry of a
one-element fraction array. The two optional integral endpoints need not be ordered. -/
structure Column (p n : ℕ) where
  L : Labelling.{0} n
  F : Matrix (Fin p) (Fin n) ℤ
  b : Fin p → ℤ
  c : Fractions n
  Fₜ : Fin p → ℤ
  γₜ : L.G
  cₜ : Fractions 1
  ℓₜ : Option ℤ
  uₜ : Option ℤ
  D : ℕ

/-- Theorem 15.1 uses the same input and answer for (1.2) as Theorems 1.4 and 1.5. -/
def ordinary (L : Labelling.{0} n) (F : Matrix (Fin p) (Fin n) ℤ)
    (b : Fin p → ℤ) (c : Fractions n) : StrictIP.Data :=
  ⟨p, n, L, F, b, c⟩

namespace Column

variable (X : Column p n)

/-- Theorem 15.1 gives a positive bound on minors of order rank(F). -/
def Bounded : Prop :=
  1 ≤ X.D ∧ RankMinors X.F X.D

/-- Theorem 15.1 appends the new column, label, cost and endpoints to (1.2).
The final input is the unary index D occupying D + 1 words. -/
def input : Value :=
  .pair (.pair (ordinary X.L X.F X.b X.c).input
    (.pair (.integerVector X.Fₜ) (.pair (.groupIndex X.L.e X.γₜ)
      (.pair (.fractions X.cₜ) (.pair (.endpoint X.ℓₜ) (.endpoint X.uₜ)))))) (.idx X.D)

/-- Theorem 15.1 outputs. In y = (x,t) the first n entries are x and the last is t.
The same convention splits each improving direction into (z,w). -/
def Correct : Answer (n + 1) → Prop :=
  Outcome (fun y ↦
      let x := fun i : Fin n ↦ y i.castSucc
      let t := y (Fin.last n)
      (∀ i, (X.F *ᵥ x) i + t * X.Fₜ i ≤ X.b i) ∧
        (∀ l, X.ℓₜ = some l → l ≤ t) ∧ (∀ u, X.uₜ = some u → t ≤ u) ∧
        evaluate X.L.γ x + t • X.γₜ = X.L.r)
    (fun y ↦
      let z := fun i : Fin n ↦ y i.castSucc
      let w := y (Fin.last n)
      (∀ i, (X.F *ᵥ z) i + w * X.Fₜ i ≤ 0) ∧
        (∀ l, X.ℓₜ = some l → 0 ≤ w) ∧ (∀ u, X.uₜ = some u → w ≤ 0) ∧
        evaluate X.L.γ z + w • X.γₜ = 0)
    (fun y ↦ evaluate X.c.val (fun i ↦ y i.castSucc) + y (Fin.last n) • X.cₜ.val 0)

/-- Theorem 15.1 treats a solver for (1.2) as a hypothesis. Each call can change b, c
and r. The solver always uses the original F and γ. -/
abbrev Solver := (Fin p → ℤ) → Fractions n → X.L.G → Answer n

/-- The solver in Theorem 15.1 must supply exactly the outputs of Theorem 1.1.
No tie-breaking rule or optimal value is assumed. -/
def IsSolver (solve : X.Solver) : Prop :=
  ∀ b c r, (ordinary { X.L with r := r } X.F b c).problem.Correct (solve b c r)

/-- Theorem 15.1. An `ask` takes a complete (1.2) input with the original F and γ.
Only the solver's internal work is external. Charge the request and answer words,
count the call and record the reply width. Bound each request using only the original
dimensions, D, group order and input width, even after receiving large replies. -/
def solverCall (solve : X.Solver) (width : ℕ) (request : Value) (cost : Cost)
    (reply : Value) : Prop :=
  request.width ≤ width ∧
  ∃ b c r, request = (ordinary { X.L with r := r } X.F b c).input ∧
    reply = .ipAnswer (solve b c r) ∧ cost = .answer request reply

/-- Theorem 15.1. The integer program computes every loop count, forms any pair of
saved data and a reply, and returns a correct answer. `cost.calls` counts actual requests,
and `cost.seen` is the largest register width in their replies. -/
def Reduces (P : ICode) (d e : ℕ) (solve : X.Solver) : Prop :=
  let s := (overQ X.F).rank
  let size := p + n + X.L.m + X.D
  let requestWidth := (size + X.input.width + 2)^e
  IWithRequests (X.solverCall solve requestWidth) P X.input fun cost out ↦
    cost.calls ≤ 2 * (s + X.L.m) * X.D + 1 ∧
    cost.time ≤ (size + 2)^d ∧
    cost.bits ≤ (size + X.input.width + cost.seen + 2)^e ∧
    ∃ a, out = .ipAnswer a ∧ X.Correct a

end Column

/-- Theorem 15.1. The same two programs work for every finite abelian group.
For each fixed G and family H of matrices and labels, the bounds may depend on G.
The additive equivalence translates the numbered labels. -/
def Preserves (base enlarged : ICode) (G : Type) [AddCommGroup G] [Fintype G] (a : ℕ)
    (H : ∀ {p n : ℕ}, Matrix (Fin p) (Fin n) ℤ → (Fin n → G) → Prop) : Prop :=
  (∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (g : L.G ≃+ G)
    (F : Matrix (Fin p) (Fin n) ℤ) (b : Fin p → ℤ) (c : Fractions n), H F (g ∘ L.γ) →
      let I := ordinary L F b c
      Solves base d e I.size I.input I.problem.Correct) →
  ∃ d e : ℕ, ∀ {p n : ℕ} (X : Column p n) (g : X.L.G ≃+ G),
    H X.F (g ∘ X.L.γ) → X.Bounded → X.D ≤ (p + n + 2)^a →
    Solves enlarged d e (p + n + X.L.m) X.input X.Correct

/-- Theorem 15.1 (Adjoining a column).
Given D as an index, adjoining a column preserves all three outcomes with at most 2(s + |G|)D + 1
calls to a solver for (1.2), polynomial additional cost in the dimensions, D and |G|, and
polynomial bit lengths in the input and replies. Substitution gives one program for all G,
strongly polynomial for each fixed group when D is polynomially bounded and the original
solver is strongly polynomial for that group. -/
theorem adjoiningColumn :
    (∃ (P : ICode) (d e : ℕ), ∀ {p n : ℕ} (X : Column p n), X.Bounded →
      ∀ solve : X.Solver, X.IsSolver solve → X.Reduces P d e solve) ∧
    -- Substitute the base solver once. Only the complexity bounds depend on G.
    (∀ base : ICode, ∃ enlarged : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (a : ℕ) (H : ∀ {p n : ℕ}, Matrix (Fin p) (Fin n) ℤ → (Fin n → G) → Prop),
      Preserves base enlarged G a H) := by
  sorry

end GroupConstrainedIP

end GroupOptimization
