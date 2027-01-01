import GeneralDeltaChallenges.Paper6Tables

/-! # Lemma 6.4(2), operations on priced step-exchange menus

An affine map on keys that takes every root to a root or zero is the
root composition here. Coincident images retain the least price. The
label map may include an additive function of the old keys. A tilt
may depend affinely on the key and nondecreasingly affinely on cost.
The scan charges two comparisons per entry per visited interval and
three operations per level for scaling and the stopping test. -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns GroupConstrainedIP

def scan {m : ℕ} (w : Fin m → ℚ) (t : ℚ) : ℕ → ℚ × ℕ
  | 0 => (t,0)
  | k+1 =>
    if ∀ i, w i ≤ 2*t → w i ≤ t then (t,2*m+3)
    else
      let z := scan w (t/2) k
      (z.1,z.2 + (2*m+3))

noncomputable section
open scoped Classical

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def transform (T : Menu G) (M : Triple →+ Triple) (z : Triple)
    (f : G →+ H) (g : Triple →+ H) (a : H) (b : ℤ) (p : Triple →+ ℤ) (d : ℤ) :
    Family (Fin T.size) H :=
  ⟨univ,fun i ↦ M (T.q i) + z,fun i ↦ f (T.h i) + g (T.q i) + a,
    fun i ↦ b * T.c i + p (T.q i) + d⟩

def RootComposition : Prop :=
  ∀ {G H : Type} [AddCommGroup G] [AddCommGroup H] (T : Menu G)
    (M : Triple →+ Triple) (z : Triple) (f : G →+ H) (g : Triple →+ H) (a : H)
    (b : ℤ) (p : Triple →+ ℤ) (d : ℤ),
    T.Exchange → (∀ x ∈ W, M x ∈ W) →
    (∀ u ∈ UnitTransferOrZero, M u ∈ UnitTransferOrZero) → z ∈ W → 0 ≤ b →
    Realization (transform T M z f g a b p d)

def restrict (T : Menu G) (P : Fin T.size → Prop) : Family (Fin T.size) G :=
  ⟨univ.filter P,T.q,T.h,T.c⟩

def BoxRestriction : Prop :=
  ∀ {G : Type} [AddCommGroup G] (T : Menu G) (l u : Triple), T.Exchange →
    Realization (restrict T fun i ↦ Box l u (T.q i))

def half (t x : Triple) : ℤ := (∑ k, |x k - t k|) / 2

def penalty (T : Menu G) (t : Triple) : Menu G :=
  { T with c := fun i ↦ T.c i + half t (T.q i) }

def HalfPenalty : Prop :=
  ∀ {G : Type} [AddCommGroup G] (T : Menu G) (t : Triple), T.Exchange → t ∈ W →
    (∀ i, 2 * half t (T.q i) = ∑ k, |T.q i k - t k|) ∧ (penalty T t).Exchange

def Tilt (T : Menu G) (w : Fin T.size → ℚ) : Prop :=
  (∀ i, 0 ≤ w i) ∧
  ∀ i j k l, T.q i + T.q j = T.q k + T.q l → T.c i + T.c j ≤ T.c k + T.c l →
    w i + w j ≤ w k + w l

def Truncation : Prop :=
  ∀ {G : Type} [AddCommGroup G] (T : Menu G) (w : Fin T.size → ℚ) (t : ℚ),
    T.Exchange → Tilt T w → 0 < t →
    let z := scan w t T.size
    t / 2^T.size ≤ z.1 ∧ z.1 ≤ t ∧ z.2 ≤ T.size*(2*T.size+3) ∧
      Realization (restrict T fun i ↦ w i ≤ z.1)

def Closure : Prop := RootComposition ∧ BoxRestriction ∧ HalfPenalty ∧ Truncation

end
end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
