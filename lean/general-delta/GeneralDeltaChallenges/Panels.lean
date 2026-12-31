import GeneralDeltaChallenges.RegularPricing

/-! # Finite branching with an explicit comparison

The rows P complement the input equations H in their sum with the
comparison equations T. The rows W complement T in the same sum.
The initial values of f and t in the comparison task are placeholders.
The program will determine both right sides for each branch.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM.Machine GroupConstrainedIP

def Task.retarget (J : Task) (f : Fin J.h → ℤ) (t : Fin J.r → ℤ) : Task :=
  { J with f := f, t := t }

structure Panel where
  J : Task
  p : ℕ
  j : ℕ
  H : Matrix (Fin p) (Fin J.n) ℤ
  b : Fin p → ℤ
  P : Matrix (Fin j) (Fin J.n) ℤ

namespace Panel

variable (D : Panel)

def A : Matrix (Fin (D.p + D.j)) (Fin D.J.n) ℤ :=
  Matrix.of (Fin.append D.H D.P)

def rhs (v : Fin D.j → ℤ) : Fin (D.p + D.j) → ℤ := Fin.append D.b v

/-- Equality of kernels over the integers suffices to compare readings. -/
structure Valid (k L : ℕ) : Prop where
  few : D.j ≤ k
  entry : ∀ a i, |D.P a i| ≤ (L : ℤ)
  full : LinearIndependent ℚ (overQ D.A).row
  same : ∀ x : Fin D.J.n → ℤ, D.A *ᵥ x = 0 ↔ D.J.T *ᵥ x = 0 ∧ D.J.W *ᵥ x = 0

def Covers (P : Task → Prop) (M : ℕ) : Prop :=
  ∀ (f : Fin D.J.h → ℤ) (t : Fin D.J.r → ℤ),
    (∀ a, |t a| ≤ ((D.J.n * M : ℕ) : ℤ)) → P (D.J.retarget f t)

def input (I : Box D.J.n) (c : Fin D.J.n → ℤ) : Value :=
  .pair (D.J.query I c) (.pair (.integerMatrix D.H)
    (.pair (.integerVector D.b) (.integerMatrix D.P)))

def feasible (I : Box D.J.n) (x : Fin D.J.n → ℤ) : Prop :=
  I.Contains x ∧ D.H *ᵥ x = D.b ∧ label D.J.L.γ x = D.J.L.r

def optimal (I : Box D.J.n) (c : Fin D.J.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, D.feasible I x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ D.feasible I x ∧
    ∀ y, D.feasible I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

end Panel

def PanelPricing (P : Panel → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ D : Panel, P D → ∀ (I : Box D.J.n) (c : Fin D.J.n → ℤ),
    let x := D.input I c
    Runs q d e (cost x) x (D.optimal I c)

def PanelTransfer : Prop :=
  ∀ (P : Task → Prop) (k L M : ℕ), UniformExact P →
    PanelPricing fun D ↦ D.Valid k L ∧ (∀ a i, |D.J.W a i| ≤ (M : ℤ)) ∧ D.Covers P M

end GroupOptimization.GeneralDeltaIP.Gain
