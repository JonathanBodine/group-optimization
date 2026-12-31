import GeneralDeltaChallenges.FiberPricing
import GeneralDeltaChallenges.PriceLP

/-! # Machine interfaces for constrained pricing

An internal request carries the seeded input of the restricted LP,
the complete algebraic data and any auxiliary factor representation.
The same factor representation works for arbitrary pin changes and costs.
All procedures below are ordinary oracle-free integer programs.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP

def Box.input {N : ℕ} (I : Box N) : Value :=
  .pair (.integerVector I.lower) (.integerVector I.upper)

/-- The extra data can encode the supplied comparison or a decomposition. -/
structure Task where
  n : ℕ
  h : ℕ
  r : ℕ
  L : Labelling.{0} n
  T : Matrix (Fin h) (Fin n) ℤ
  W : Matrix (Fin r) (Fin n) ℤ
  f : Fin h → ℤ
  t : Fin r → ℤ
  S : ℕ
  extra : Value

namespace Task

variable (J : Task)

def fiber : Fiber J.n J.h J.r J.L.G := ⟨J.T,J.W,J.L.γ,J.f,J.t,J.L.r⟩

def data : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.pair (.integerMatrix J.W) (.integerVector J.t))
    (.pair (.idx J.S) (.pair J.L.input
      (.pair (.integerMatrix J.T) (.pair (.integerVector J.f) J.extra)))))

def query (I : Box J.n) (c : Fin J.n → ℤ) : Value :=
  .pair J.data (.pair I.input (.integerVector c))

def test (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ) : Value :=
  .pair (J.query I c) (.rat V)

/-- Restrictions independent of the objective and pins. -/
def Good (R M : ℕ) : Prop :=
  J.r ≤ R ∧ (∀ i j, |J.W i j| ≤ (M : ℤ)) ∧
    (∀ i, |J.t i| ≤ ((J.n * M : ℕ) : ℤ)) ∧ J.fiber.ThresholdAt J.S

def lower (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ) : Prop :=
  ∀ x, J.fiber.Exact I x → V ≤ c ⬝ᵥ x

def optimal (I : Box J.n) (c : Fin J.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, J.fiber.Exact I x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ J.fiber.Exact I x ∧
    ∀ y, J.fiber.Exact I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

def relaxed (I : Box J.n) (c : Fin J.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, J.fiber.Relaxed I J.S x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ J.fiber.Relaxed I J.S x ∧
    ∀ y, J.fiber.Relaxed I J.S y → c ⬝ᵥ x ≤ c ⬝ᵥ y

end Task

variable {Ω : Type} (J : Ω → Task)

/-- Charge time to the words and maximum register width of the actual request. -/
def cost (v : Value) : ℕ := v.words + v.width

def FactorCode : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i (I : Box (J i).n) (b : Fin (J i).n → ℤ),
    let x := (J i).query I b
    Runs q d e (cost x) x ((J i).relaxed I b)

def DecisionCode : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i (I : Box (J i).n) (c : Fin (J i).n → ℤ) (V : ℤ),
    let x := (J i).test I c V
    Runs q d e (cost x) x fun out ↦
      ∃ b : Bool, out = .bit b ∧ (b = true ↔ (J i).lower I c V)

/-- A separate code may be chosen for each fixed cost-width degree. -/
def ExactCode : Prop :=
  ∀ k : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ i (I : Box (J i).n) (c : Fin (J i).n → ℤ),
    (2 * (norm c).natAbs).size ≤ ((J i).n + 2)^k →
    let x := (J i).query I c
    Runs q d e (cost x) x ((J i).optimal I c)

def DecisionReduction : Prop :=
  ∀ {Ω : Type} (J : Ω → Task) (R M : ℕ),
    (∀ i, (J i).Good R M) → FactorCode J → DecisionCode J

def SearchReduction : Prop :=
  ∀ {Ω : Type} (J : Ω → Task), DecisionCode J → ExactCode J

def FactorReduction : Prop :=
  ∀ {Ω : Type} (J : Ω → Task) (R M : ℕ),
    (∀ i, (J i).Good R M) → FactorCode J → ExactCode J

end GroupOptimization.GeneralDeltaIP.Gain
