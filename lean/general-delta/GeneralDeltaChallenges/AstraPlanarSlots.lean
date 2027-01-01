import GeneralDeltaChallenges.Paper6Planar

/-! # Runs, slots and the four-point identity (G.1–2) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar ResiduePatterns Paper.S6.Tables
open scoped Classical

variable {p m a b c d : ℕ} {X S T U : Finset ℕ}

def runOf (n : Fin 3 → ℕ) (k : ℕ) : Fin 3 :=
  if k < n 0 then 0 else if k < n 0 + n 1 then 1 else 2

def traceAt (l : Triple) (n : Fin 3 → ℕ) (S : Finset ℕ) : Triple :=
  fun i ↦ l i + (S.filter (fun k ↦ runOf n k = i)).card

/-- Require the inequality only if the four values are finite. -/
def RootsOn (l u : Triple) (f : Triple → ℤ) :=
  ∀ q a b, root a → root b → (a = b ∨ a ⬝ᵥ b = 1) →
    Box l u q → Box l u (q+a) → Box l u (q+b) → Box l u (q+a+b) →
    f (q+a) + f (q+b) ≤ f q + f (q+a+b)

def slotValue (p : ℕ) (l : Triple) (n : Fin 3 → ℕ) (f : Triple → ℤ) (S : Finset ℕ) :=
  f (traceAt l n S) - f (traceAt l n (range p))

def FourPoint : Prop :=
  ∀ (p m : ℕ) (l : Triple) (n : Fin 3 → ℕ) (f : Triple → ℤ),
    l 0 + l 1 + l 2 + p = 0 → p + m = n 0 + n 1 + n 2 →
    RootsOn l (fun i ↦ l i + n i) f → Plucker p m (slotValue p l n f)

def Four (p m : ℕ) (V : Finset ℕ → ℝ) :=
  ∀ ⦃X a b c d⦄, Quad p m X a b c d →
    V (addPair X a c) + V (addPair X b d) =
      min (V (addPair X a b) + V (addPair X c d)) (V (addPair X a d) + V (addPair X b c))

def Determine : Prop :=
  ∀ {p m : ℕ} {V W : Finset ℕ → ℝ}, Four p m V → Four p m W →
    (∀ r ≤ p, ∀ a ≤ m, V (rect p r a) = W (rect p r a)) →
    ∀ S, Slots p m S → V S = W S

end GroupOptimization.GeneralDeltaIP.Astra.Planar
