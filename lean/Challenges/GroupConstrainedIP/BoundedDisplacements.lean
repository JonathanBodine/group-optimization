module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer
public import Challenges.GroupConstrainedIP.Relaxation

/-!
# Corollary 2.4. Reduction to bounded displacements
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace IP.Instance

open Polyhedra Matrix

variable {p n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] (P : Instance p n G)

/-- Optimal before imposing the label in Corollary 2.4. -/
def Baseline (x : Vec ℤ n) : Prop :=
  P.Contains x ∧ ∀ y, P.Contains y → evaluate P.c x ≤ evaluate P.c y

/-- The displacement radius m − 1 of Corollary 2.4. -/
def radius (G : Type) [Fintype G] : ℤ := ↑(Fintype.card G - 1)

/-- The reduced system of Corollary 2.4 has right-hand side zero and a box containing the
unlabelled optimum zero. -/
def Centered : Prop :=
  P.b = 0 ∧ P.Baseline 0 ∧ ∀ j, ∃ l u,
    P.lower j = some l ∧ P.upper j = some u ∧
    -radius G ≤ l ∧ l ≤ 0 ∧ 0 ≤ u ∧ u ≤ radius G

end IP.Instance

namespace GroupConstrainedIP

open Polyhedra Matrix GroupSFM.Machine Center

open IP

/-- Corollary 2.4. Translate the bounds by the ordinary working optimum x₀ and intersect
with [−(m−1), m−1]. An infinite endpoint contributes only the radius constraint. -/
def displacementQuery (I : Center.Data) (x₀ : Vec ℤ I.n) (c : Fractions I.n) : Center.Data :=
  let R : ℤ := ↑(I.L.m - 1)
  let S : IP.System I.p I.n :=
    { T := I.sys.T
      b := 0
      lower := fun j ↦ some (max (-R) ((I.sys.lower j).elim (-R) fun l ↦ l - x₀ j))
      upper := fun j ↦ some (min R ((I.sys.upper j).elim R fun u ↦ u - x₀ j)) }
  ⟨I.p, I.n, { I.L with r := I.L.r - evaluate I.L.γ x₀ }, S, c⟩

/-- Corollary 2.4. Keep the finite objective or save an improving integral direction of
label zero and switch to feasibility. The flag is true when the cost is kept. -/
def WorkingOptimum (I : Center.Data) (keep : Bool) (x₀ r : Vec ℤ I.n) (c : Fractions I.n) :=
  I.sys.Contains x₀ ∧
  (∀ y, I.sys.Contains y → evaluate c.val x₀ ≤ evaluate c.val y) ∧
  if keep then
    c.val = I.c.val ∧ ∀ y, I.problem.Relaxed y → evaluate I.c.val x₀ ≤ I.c.val ⬝ᵥ y
  else
    c.val = 0 ∧ I.sys.Recession r ∧ evaluate I.L.γ r = 0 ∧ evaluate I.c.val r < 0

/-- Corollary 2.4. Add x₀ back to the returned displacement. The bounded query cannot
be unbounded. An infeasibility reply must give infeasibility for the original problem. -/
def LiftDisplacement (I : Center.Data) (keep : Bool) (x₀ r : Vec ℤ I.n) (c : Fractions I.n)
    (a result : Answer I.n) :=
  I.problem.Correct result ∧
  match a with
  | .infeasible => result = .infeasible
  | .optimal y =>
    result = (if keep then .optimal (x₀+y) else .unbounded (x₀+y) r) ∧
    (∀ x, I.problem.Feasible x → evaluate c.val (x₀+y) ≤ evaluate c.val x)
  | .unbounded _ _ => False

/-- Corollary 2.4. A false first bit reports an empty LP. Otherwise save the objective flag,
ordinary optimum and direction (ignored for finite cost) beside the translated query.
The clipped box retains a working optimum whenever the prescribed label is attainable.
The preparation and recovery runs pay for all saved data and the actual solver reply. -/
def TranslatedDisplacements (I : Center.Data) (post : ICode) (d e C : ℕ) (out : Value) :=
  (out = noResult ∧ (¬∃ x, I.problem.Relaxed x) ∧ I.problem.Correct .infeasible) ∨
  ∃ keep x₀ r c, WorkingOptimum I keep x₀ r c ∧
    let memory := Value.pair (.bit keep) (.pair (.integerVector x₀) (.integerVector r))
    let J := displacementQuery I x₀ c
    out = withResult (.pair memory J.input) ∧ J.problem.Centered ∧
    ((∃ y, J.problem.Feasible y) ↔ ∃ x, I.problem.Feasible x) ∧
    ((∃ x, I.problem.Feasible x) → ∃ y : Vec ℤ I.n,
      J.problem.Correct (.optimal y) ∧ I.problem.Feasible (x₀+y) ∧
      ∀ x, I.problem.Feasible x → evaluate c.val (x₀+y) ≤ evaluate c.val x) ∧
    ∀ a, J.problem.Correct a →
      let data := Value.pair I.input (.pair memory (.ipAnswer a))
      Solves post d e data.words data (LiftDisplacement I keep x₀ r c a) C

/-- Corollary 2.4 (Reduction to bounded displacements). Compute the actual translated
instance in strongly polynomial time. Preserve feasibility and lift every correct answer,
including the saved direction when the original LP is unbounded. Both stages use
degrees computable from the group order and a common coefficient C for each G. -/
theorem boundedDisplacements :
    ∃ (pre post : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ I : Center.Data, (I.L.G ≃+ G) → TotallyUnimodular I.sys.T →
        let d := time I.L.m
        let b := bits I.L.m
        Runs pre d b I.size I.input (TranslatedDisplacements I post d b C) C := by
  sorry

end GroupConstrainedIP

end GroupOptimization
