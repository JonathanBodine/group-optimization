import GeneralDeltaChallenges.Paper1Pricing

/-! # Lemma 18.5 and Proposition 18.6. Oracle pricing on an arbitrary finite set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

structure Job (k : ℕ) where
  n : ℕ
  F : Mat ℤ k n
  t : Vec ℤ k
  p : Vec ℤ n
  l : Vec ℤ n
  u : Vec ℤ n
  ordered : l ≤ u

/-- Integer encoding of (z/d,w/d), with positive common denominator. -/
structure Quote (k : ℕ) where
  w : Vec ℤ k
  z : ℤ
  d : ℤ
  pos : 0 < d

variable {k : ℕ}

def Quote.value (A : Quote k) : ℚ := A.z / (A.d : ℚ)
def Quote.vec (A : Quote k) : Vec ℚ k := fun i ↦ A.w i / (A.d : ℚ)
def Quote.encode (A : Quote k) : Value :=
  .pair (.integerVector A.w) (.pair (.rat A.z) (.rat A.d))

namespace Job

variable (J : Job k)

abbrev Point := Vec ℤ J.n
abbrev Family := Finset J.Point

def inside (X : J.Family) := ∀ x ∈ X, x ∈ Set.Icc J.l J.u
def levels (X : J.Family) := (X.image (J.F *ᵥ ·)).card
def residual (x : J.Point) := J.F *ᵥ x - J.t
def eligible (m : ℕ) (x : J.Point) := ∀ i, (m : ℤ) ∣ J.residual x i
def filter (X : J.Family) (m : ℕ) := X.filter (J.eligible m)
def exact (X : J.Family) (x : J.Point) := x ∈ X ∧ J.F *ᵥ x = J.t

def Q : ℤ := 2 + ∑ i, (J.u i - J.l i)
def low := ∑ i, min (J.p i * J.l i) (J.p i * J.u i)
def profit (x : J.Point) := 1 + J.Q^J.n * (J.p ⬝ᵥ x - J.low) +
    ∑ i, J.Q^i.val * (x i - J.l i)

def mixture (X : J.Family) (f : J.Point → ℤ) :=
  ∀ {ι : Type} [Fintype ι] (x : ι → J.Point), (∀ i, x i ∈ X) →
    ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ j, ∑ i, w i * ((J.F *ᵥ x i) j : ℝ) = (J.t j : ℝ)) →
    ∃ y, J.exact X y ∧ ∑ i, w i * (f (x i) : ℝ) ≤ (f y : ℝ)

def best (X : J.Family) (a : J.Point) : Option J.Point → Prop
  | none => X = ∅
  | some x => x ∈ X ∧ ∀ y ∈ X, a ⬝ᵥ y ≤ a ⬝ᵥ x

def solves (X : J.Family) : Option J.Point → Prop
  | none => ¬ ∃ x, J.exact X x
  | some x => J.exact X x ∧ ∀ y, J.exact X y → J.p ⬝ᵥ y ≤ J.p ⬝ᵥ x

def bound (X : J.Family) (m : ℕ) (z : ℚ) (w : Vec ℚ k) :=
  0 ≤ z ∧ ∀ x ∈ J.filter X m, (J.profit x : ℚ) ≤ z + intVec ℚ (J.residual x) ⬝ᵥ w

def certificate (X : J.Family) (m : ℕ) (z : ℚ) (w : Vec ℚ k) :=
  J.bound X m z w ∧ (z = 0 ∨ ∃ x, J.exact X x ∧ z = J.profit x)

def admits (X : J.Family) (m : ℕ) := ∃ z w, J.certificate X m z w

def c : J.Point := fun i ↦ J.Q^J.n * J.p i + J.Q^i.val
def ask (A : Quote k) : J.Point := A.d • J.c - J.Fᵀ *ᵥ A.w

def bad (A : Quote k) (x : J.Point) :=
  A.z + J.residual x ⬝ᵥ A.w < J.profit x * A.d

def decode (A : Quote k) : J.Point := fun i ↦
  J.l i + ((A.z / A.d - 1) / J.Q^i.val % J.Q)

def valid (A : Quote k) := J.F *ᵥ J.decode A = J.t ∧ A.z = J.profit (J.decode A) * A.d
def result (A : Quote k) : Option J.Point := if A.z = 0 then none else some (J.decode A)

def data : Value :=
  .pair (.idx J.n) (.pair (.pair (.integerMatrix J.F) (.integerVector J.t))
    (.pair (.integerVector J.p) (.pair (.integerVector J.l) (.integerVector J.u))))

def store (xs : List J.Point) : Value := .vec xs.length fun i ↦ .integerVector (xs.get i)

def input (m : ℕ) (xs : List J.Point) (x : J.Point) :=
  Value.pair J.data (.pair (.idx m) (.pair (J.store xs) (.integerVector x)))

/-- Use the same program before the oracle call with x = l, then on a
returned point to test the inequality. Both possible updates are included. -/
def packet (m : ℕ) (xs : List J.Point) (A : Quote k) (x : J.Point) : Value :=
  .pair A.encode (.pair (.integerVector (J.ask A)) (.pair (.bit (decide (J.bad A x)))
    (.pair (.bit (decide (A.z = 0))) (.pair (.integerVector (J.decode A))
      (.pair (.bit (decide (J.valid A))) (.pair (.idx (m+1)) (J.store (x :: xs))))))))

abbrev Rule := ℕ → List J.Point → Quote k

/-- A call index lets the oracle break ties differently even for repeated queries. -/
abbrev Oracle := ℕ → ℕ → J.Point → Option J.Point

def violation (A : Quote k) (ans : Option J.Point) := ∃ x, ans = some x ∧ J.bad A x

def stop (test : J.Point → Bool) (A : Quote k) :=
  A.z = 0 ∨ J.valid A ∧ test (J.decode A) = true

def charge (d m : ℕ) (xs : List J.Point) := 2 * (J.n + xs.length + m + 2)^d + 1

/-- Deterministic interaction. The state contains only the modulus and the
recorded points. Counters track calls, optional membership tests and work.
With check = false, test is the constant true function. -/
inductive Play (rule : J.Rule) (oracle : J.Oracle) (test : J.Point → Bool)
    (check : Bool) (d : ℕ) :
    ℕ → ℕ → List J.Point → ℕ → Quote k → ℕ → ℕ → ℕ → Prop
  | finish {i m xs} :
    ¬ J.violation (rule m xs) (oracle i m (J.ask (rule m xs))) →
    J.stop test (rule m xs) →
    Play rule oracle test check d i m xs m (rule m xs) 1
      (if check ∧ (rule m xs).z ≠ 0 then 1 else 0) (J.charge d m xs)
  | add {i m xs x j A calls tests work} :
    oracle i m (J.ask (rule m xs)) = some x → J.bad (rule m xs) x →
    Play rule oracle test check d (i+1) m (x :: xs) j A calls tests work →
    Play rule oracle test check d i m xs j A (calls+1) tests (J.charge d m xs + work)
  | next {i m xs j A calls tests work} :
    ¬ J.violation (rule m xs) (oracle i m (J.ask (rule m xs))) →
    ¬ J.stop test (rule m xs) →
    Play rule oracle test check d (i+1) (m+1) xs j A calls tests work →
    Play rule oracle test check d i m xs j A (calls+1) (tests + if check then 1 else 0)
      (J.charge d m xs + work)

end Job

/-- The arithmetic code has no access to X, its level count, or a successful modulus. -/
def Program (rule : ∀ J : Job k, J.Rule) (d : ℕ) :=
  ∃ (q : ICode) (e : ℕ), ∀ (J : Job k) (m : ℕ) (xs : List J.Point) (x : J.Point),
    Runs q d e (J.n + xs.length + m) (.pair (.pair (.idx 1) (.rat 1)) (J.input m xs x))
      (fun y ↦ y = J.packet m xs (rule J m xs) x)

def ExactSlices : Prop :=
  ∀ k, ∃ (rule : ∀ J : Job k, J.Rule) (d : ℕ), Program rule d ∧
    ∀ (J : Job k) (X : J.Family), J.inside X →
      (∀ c : J.Point, J.mixture X (c ⬝ᵥ ·)) →
      ∀ oracle : ℕ → J.Point → Option J.Point, (∀ i a, J.best X a (oracle i a)) →
      ∃ A calls work, J.Play (rule J) (fun i _ ↦ oracle i) (fun _ ↦ true) false d
        0 1 [] 1 A calls 0 work ∧ J.solves X (J.result A) ∧ calls ≤ 1 + J.levels X ∧
        work ≤ (1 + J.levels X) * (2 * (J.n + J.levels X + 3)^d + 1)

def LeastModulus : Prop :=
  ∀ k, ∃ (rule : ∀ J : Job k, J.Rule) (d : ℕ), Program rule d ∧
    ∀ (J : Job k) (X : J.Family), J.inside X →
      ∀ M : ℕ, 1 ≤ M → J.mixture (J.filter X M) J.profit →
      ∀ test : J.Point → Bool, (∀ x, test x = true ↔ x ∈ X) →
      ∀ oracle : J.Oracle, (∀ i m a, 1 ≤ m → m ≤ M → J.best (J.filter X m) a (oracle i m a)) →
      ∃ m A calls tests work,
        J.Play (rule J) oracle test true d 0 1 [] m A calls tests work ∧
        J.certificate X m A.value A.vec ∧ J.solves X (J.result A) ∧
        1 ≤ m ∧ m ≤ M ∧ (∀ j, 1 ≤ j → j < m → ¬ J.admits X j) ∧
        calls ≤ J.levels X + m ∧ tests ≤ m ∧
        work ≤ (J.levels X + m) * (2 * (J.n + J.levels X + m + 2)^d + 1)

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
