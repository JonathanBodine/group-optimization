import GeneralDeltaChallenges.Paper5Lattices
import GeneralDeltaChallenges.Paper5Cube

/-! # Section 14 and Proposition P.3. Transversals on the realized ring family. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

def On {V K : Type} [AddCommGroup K] (L : Finset (Finset V)) (d : ℕ) (f : Finset V → K) :=
  ∃ g : Finset V → K, Degree d g ∧ ∀ X ∈ L, g X = f X

def OnePolynomial : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℝ},
    RealReward L F → ∀ d : ℕ,
    (∀ {K : Type} [Field K] (P : Finset V → K), Degree d P → P ∅ ≠ 0 →
      (∀ X ∈ L, 0 < F X → P X = 0) → Transversal L F d) ∧
    (∀ {p : ℕ} [Fact p.Prime] (f : Finset V → ZMod p), Degree d f → f ∅ = 0 →
      (∀ X ∈ L, f X = 0 → F X ≤ 0) → Transversal L F ((p-1)*d))

def GroupTests : Prop :=
  ∀ {G V J : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype J]
    {L : Finset (Finset V)} {F : Finset V → ℝ}, RealReward L F →
    ∀ (t : ℕ) (a : J → Finset V → G) (ρ : G),
    let m := Fintype.card G
    let γ := fun X ↦ ∑ j, a j X
    (∀ p ∈ m.primeFactors, ∀ j g, On L t
      (fun X ↦ if a j X = g then (1 : ZMod p) else 0)) →
    (∃ I : (p : ℕ) → Finset V → ZMod p,
      (∀ p ∈ m.primeFactors, Degree (t*m*(p^m.factorization p-1)) (I p) ∧
        ∀ X ∈ L, I p X = 0 ∨ I p X = 1) ∧
      ∀ X ∈ L, γ X = ρ ↔ ∀ p ∈ m.primeFactors, I p X = 1) ∧
    (γ ∅ = ρ → (∀ X ∈ L, γ X = ρ → F X ≤ 0) →
      (m = 1 → Transversal L F 0) ∧
      (∀ p e : ℕ, p.Prime → m = p^e → Transversal L F (t*m*(p^e-1))))

def PolynomialTransversal : Prop :=
  ∀ (r : ℕ) (q d : Fin r → ℕ), (∀ i, (q i).Prime) → Function.Injective q →
    ∃ b : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (L : Finset (Finset V)) (F : Finset V → ℝ) (f : (i : Fin r) → Finset V → ZMod (q i)),
      RealReward L F → (∀ i, Degree (d i) (f i) ∧ f i ∅ ≠ 0) →
      (∀ X ∈ L, 0 < F X → ∃ i, f i X = 0) → Transversal L F b

def PrimaryTest : Prop :=
  ∀ (p D r : ℕ) (q d : Fin r → ℕ), p.Prime → (∀ i, (q i).Prime) →
    ∃ b : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (L : Finset (Finset V)) (F : Finset V → ℝ) (a : Finset V → ZMod p)
      (f : (i : Fin r) → Finset V → ZMod (q i)),
      RealReward L F → Degree D a → a ∅ = 0 →
      (∀ i, Degree (d i) (f i) ∧ f i ∅ ≠ 0) →
      (∀ X ∈ L, 0 < F X → (∀ i, f i X ≠ 0) → a X = 1) → Transversal L F b

end GroupOptimization.GeneralDeltaIP.AstraWalks
