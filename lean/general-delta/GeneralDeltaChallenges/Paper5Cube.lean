import GeneralDeltaChallenges.CubeDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! # Lemma 5.6. Polynomial degrees use squarefree expansions on the Boolean cube.

A vector of bits is the set of its one coordinates. A tensor is specified
by its values on tuples of basis vectors. In the second part shorter lists
of tests can be padded by zero polynomials, and repeated primes are allowed.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

/-- The sum of basis tensor coefficients on a product of sets. -/
def tensor {d p : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (A : (Fin d → V) → ZMod p) (z : Finset (Fin d × V)) :=
  ∑ u : Fin d → V, if ∀ i, (i,u i) ∈ z then A u else 0

def Nonvanishing : Prop :=
  ∀ (p d D : ℕ) (qs : List ℕ), p.Prime → 1 ≤ d → qs ≠ [] → (p :: qs).Nodup →
    (∀ q ∈ qs, Nat.Prime q) → ∃ s : ℕ,
      (qs.length = 1 → s = (16 * (D+1))^d) ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V], s ≤ Fintype.card V →
        ∀ (A : (Fin d → V) → ZMod p) (g : (q : ℕ) → Finset (Fin d × V) → ZMod q),
          (∀ v, A (fun _ ↦ v) ≠ 0) → (∀ q ∈ qs, Degree D (g q) ∧ g q ∅ ≠ 0) →
          ∃ z, tensor A z ≠ 0 ∧ ∀ q ∈ qs, g q z ≠ 0

def cubeStep (D K s q : ℕ) := s * (1 + (q-1) * K * D * (1+s)^D)

def CommonValue : Prop :=
  ∀ (D K : ℕ) (qs : List ℕ), (∀ q ∈ qs, Nat.Prime q) →
    ∀ {V : Type} [Fintype V] [DecidableEq V],
      qs.foldl (cubeStep D K) 1 ≤ Fintype.card V →
      ∀ f : (i : Fin qs.length) → Fin K → Finset V → ZMod (qs.get i),
        (∀ i j, Degree D (f i j)) →
        ∃ X : Finset V, X.Nonempty ∧ ∀ i j, f i j X = f i j ∅

def GroupIndicator : Prop :=
  ∀ {G V J : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype J]
    (t : ℕ) (a : J → Finset V → G) (ρ : G),
    let m := Fintype.card G
    (∀ p ∈ m.primeFactors, ∀ j g, Degree t
      (fun X ↦ if a j X = g then (1 : ZMod p) else 0)) →
    ∃ I : (p : ℕ) → Finset V → ZMod p,
      (∀ p ∈ m.primeFactors, Degree (t * m * (p ^ m.factorization p - 1)) (I p) ∧
        ∀ X, I p X = 0 ∨ I p X = 1) ∧
      ∀ X, (∑ j, a j X) = ρ ↔ ∀ p ∈ m.primeFactors, I p X ≠ 0

def CubeTools : Prop := Nonvanishing ∧ CommonValue ∧ GroupIndicator

end GroupOptimization.GeneralDeltaIP.Paper.S5
