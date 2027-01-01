import GeneralDeltaChallenges.Paper1
import GeneralDeltaChallenges.Paper7Interpolation
import GeneralDeltaChallenges.FiberCode

/-! # Theorem 1.5, pricing on a retained slice

Coordinates have been translated by the lower endpoints. The input to the
pricing stage includes a positive, injective affine refinement, with its
radix Q. The modulus belongs to the search state, never to the input.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

structure Slice where
  J : Gain.Task
  u : Fin J.n → ℤ
  b : ℤ
  c : Fin J.n → ℤ

namespace Slice

variable (I : Slice)

abbrev Point := Fin I.J.n → ℤ
abbrev Site := Fin I.J.r → ℤ
abbrev Quote := Gain.Price (I.J.r + 1)

def input : Value :=
  .pair I.J.data (.pair (.integerVector I.u) (.pair (.rat I.b) (.integerVector I.c)))

def X (y : I.Point) : Prop :=
  y ∈ Set.Icc 0 I.u ∧ I.J.T *ᵥ y = I.J.f ∧ Gain.label I.J.L.γ y = I.J.L.r

def sites : Finset I.Site :=
  ((Finset.Icc 0 I.u).filter I.X).image (I.J.W *ᵥ ·)

def dev (y : I.Point) := I.J.W *ᵥ y - I.J.t

def congruent (m : ℕ) (y : I.Point) : Prop :=
  ∃ z : I.Site, I.J.W *ᵥ y = I.J.t + (m : ℤ) • z

def Xm (m : ℕ) (y : I.Point) := I.X y ∧ I.congruent m y

def exact (y : I.Point) := I.X y ∧ I.J.W *ᵥ y = I.J.t

def profit (y : I.Point) := I.b + I.c ⬝ᵥ y

def affine (p : Fin (I.J.r + 1) → ℚ) (y : I.Point) : ℚ :=
  p 0 + ∑ j : Fin I.J.r, p j.succ * ((I.dev y j : ℤ) : ℚ)

def supports (m : ℕ) (p : Fin (I.J.r + 1) → ℚ) : Prop :=
  ∀ y, I.Xm m y → (I.profit y : ℚ) ≤ I.affine p y

def tight (z : ℚ) : Option I.Point → Prop
  | none => z = 0 ∧ ¬ ∃ y, I.exact y
  | some y => I.exact y ∧ z = (I.profit y : ℚ) ∧
    ∀ w, I.exact w → I.profit w ≤ I.profit y

def admits (m : ℕ) : Prop := ∃ p, I.supports m p ∧ ∃ y, I.tight (p 0) y

def objective (p : I.Quote) : I.Point :=
  p.den • I.c - I.J.Wᵀ *ᵥ (fun j ↦ p.num j.succ)

def maximizes (m : ℕ) (p : I.Quote) : Option I.Point → Prop
  | none => ¬ ∃ y, I.Xm m y
  | some y => I.Xm m y ∧ ∀ w, I.Xm m w → I.objective p ⬝ᵥ w ≤ I.objective p ⬝ᵥ y

def restricted (m : ℕ) (xs : List I.Point) (p : Fin (I.J.r + 1) → ℚ) : Prop :=
  0 ≤ p 0 ∧ ∀ y ∈ xs, I.congruent m y → (I.profit y : ℚ) ≤ I.affine p y

def minimal (m : ℕ) (xs : List I.Point) (p : I.Quote) : Prop :=
  I.restricted m xs p.val ∧ ∀ q, I.restricted m xs q → p.val 0 ≤ q 0

/-- One linear optimization over X_m. -/
structure Query where
  m : ℕ
  p : I.Quote
  y : Option I.Point

def Query.sound {I : Slice} (q : I.Query) (m : ℕ) (xs : List I.Point) : Prop :=
  q.m = m ∧ I.minimal m xs q.p ∧ I.maximizes m q.p q.y

/-- All completed nonterminal rounds, with the same list across moduli. -/
inductive Prefix : ℕ → List I.Point → List I.Query → Prop
  | start : Prefix 1 [] []
  | add {m xs qs} (q : I.Query) (y : I.Point) : Prefix m xs qs →
    q.sound m xs → q.y = some y → I.affine q.p.val y < (I.profit y : ℚ) →
    Prefix m (y :: xs) (q :: qs)
  | next {m xs qs} (q : I.Query) : Prefix m xs qs → q.sound m xs →
    I.supports m q.p.val → ¬ I.admits m → Prefix (m + 1) xs (q :: qs)

def pointOut : Option I.Point → Value
  | none => noResult
  | some y => withResult (.integerVector y)

def Query.encode {I : Slice} (q : I.Query) : Value :=
  .pair (.idx q.m) (.pair q.p.encode (I.pointOut q.y))

def result (m : ℕ) (p : I.Quote) (y : Option I.Point) : Value :=
  .pair (.idx m) (.pair p.encode (I.pointOut y))

def transcript (qs : List I.Query) : Value :=
  .vec qs.length fun i ↦ (qs.get i).encode

/-- Includes the transcript of the separation queries (in reverse order). -/
def correct (M : ℕ) (out : Value) : Prop :=
  ∃ (m : ℕ) (p : I.Quote) (y : Option I.Point) (xs : List I.Point)
      (qs : List I.Query) (ans : Option I.Point),
    let q : I.Query := ⟨m,p,ans⟩
    out = .pair (I.result m p y) (I.transcript (q :: qs)) ∧
    I.Prefix m xs qs ∧ q.sound m xs ∧ I.supports m p.val ∧ I.tight (p.val 0) y ∧
    1 ≤ m ∧ m ≤ M ∧ (∀ j, 1 ≤ j → j < m → ¬ I.admits j) ∧
    (q :: qs).length ≤ I.sites.card + m

end Slice

end GroupOptimization.GeneralDeltaIP.Paper.S1
