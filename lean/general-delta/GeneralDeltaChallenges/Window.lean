import GeneralDeltaChallenges.Main
import Challenges.GroupConstrainedIP.Lemmas.LinearData

/-!
# A proximity box in the original row coordinates

This variant of fact 8eb034986983d9e2(1) uses Paper II's proximity bound
with a singleton group. It retains the original coefficients and uses a
closed radius. Only the widths are small indices. The endpoints, the
objective and the input matrix can still have long scalar encodings.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Window

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM.Machine

/-- A working LP vertex, plus an improving integer direction when the
original objective is unbounded on the relaxation. -/
structure Query (I : Instance) (Δ : ℕ) where
  v : Fractions I.n
  ray : Option (Vec ℤ I.n)

variable {I : Instance} {Δ : ℕ}

namespace Query

variable (Q : Query I Δ)

/-- In the unbounded case the box is used for integer feasibility. -/
def f : Vec ℤ I.n := if Q.ray.isSome then 0 else I.c

def lower : Vec ℤ I.m := fun i ↦ ⌈(overQ I.A *ᵥ Q.v.val) i - ((I.n * Δ : ℕ) : ℚ)⌉

def upper : Vec ℤ I.m := fun i ↦
  min ⌊(overQ I.A *ᵥ Q.v.val) i + ((I.n * Δ : ℕ) : ℚ)⌋ (I.b i)

/-- The working LP optimizes the same objective as the box. -/
structure Valid : Prop where
  positive : 1 ≤ Δ
  vertex : Vertex I.A (intVec ℚ I.b) Q.v.val
  lpOptimal : ∀ y, Circuits.realMat I.A *ᵥ y ≤ intVec ℝ I.b →
    intVec ℝ Q.f ⬝ᵥ y ≤ intVec ℝ Q.f ⬝ᵥ ratVec ℝ Q.v.val
  improving : ∀ d, Q.ray = some d → I.A *ᵥ d ≤ 0 ∧ 0 < I.c ⬝ᵥ d
  nearby : (∃ x, I.A *ᵥ x ≤ I.b) → ∃ z, I.A *ᵥ z ≤ I.b ∧
    (∀ x, I.A *ᵥ x ≤ I.b → Q.f ⬝ᵥ x ≤ Q.f ⬝ᵥ z) ∧
    ∀ i, |(overQ I.A *ᵥ (intVec ℚ z - Q.v.val)) i| ≤ ((I.n * Δ : ℕ) : ℚ)

/-- Required answer from the bounded maximization subroutine. -/
def Best : Option (Vec ℤ I.n) → Prop
  | none => ∀ x, ¬ (Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper)
  | some z => (Q.lower ≤ I.A *ᵥ z ∧ I.A *ᵥ z ≤ Q.upper) ∧
      ∀ x, Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper → Q.f ⬝ᵥ x ≤ Q.f ⬝ᵥ z

def recover (a : Option (Vec ℤ I.n)) : Answer I.n :=
  match a, Q.ray with
  | none, _ => .infeasible
  | some x, none => .optimal x
  | some x, some d => .unbounded x d

/-- The optional ray uses the same vector encoding as a box reply. -/
def vector {n : ℕ} : Option (Vec ℤ n) → Value
  | none => noResult
  | some x => withResult (.integerVector x)

def input : Value :=
  .pair (.fractions Q.v) (.pair (vector Q.ray) (.pair (.integerVector Q.f)
    (.pair (.integerVector Q.lower) (.pair (.integerVector Q.upper)
      (.vec I.m fun i ↦ .idx (Q.upper i - Q.lower i).toNat)))))

end Query

/-- A zero-column input is decided outright. At positive dimension a
direct answer is permitted only if it proves integer infeasibility. -/
def Reply (I : Instance) (Δ : ℕ) (out : Value) : Prop :=
  (∃ a, out = .pair (.bit false) (.ipAnswer a) ∧ I.Correct a ∧
    (I.n = 0 ∨ a = .infeasible)) ∨
  ∃ Q : Query I Δ, out = withResult Q.input ∧ Q.Valid ∧ 0 < I.n

/-- Cost of finding the working vertex, preparing the bounded query and
handling the early exits, starting with just the original integer input. -/
def Preprocessing (Δ : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, I.Promised Δ →
    Runs q d e (I.m + I.n) I.input (Reply I Δ)

/-- Interface for the remaining bounded maximization step. This subroutine
also has access to the original input and may use the validity guarantee. -/
def BoxSolverOn (Δ : ℕ) (P : Instance → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ (I : Instance) (Q : Query I Δ),
    P I → 0 < I.n → Q.Valid →
    Runs q d e (I.m + I.n) (.pair I.input Q.input)
      fun out ↦ ∃ a, out = Query.vector a ∧ Q.Best a

abbrev BoxSolver (Δ : ℕ) := BoxSolverOn Δ (fun I ↦ I.Promised Δ)

end GroupOptimization.GeneralDeltaIP.Window
