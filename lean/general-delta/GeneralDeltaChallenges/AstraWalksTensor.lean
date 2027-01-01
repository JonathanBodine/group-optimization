import GeneralDeltaChallenges.Paper5Cube

/-! # Sections 14 and O. Explicit thresholds on the Boolean cube. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

def Density : Prop :=
  ∀ {V K : Type} [Fintype V] [DecidableEq V] [AddCommGroup K] {D : ℕ}
    {f : Finset V → K}, Degree D f → (∃ X, f X ≠ 0) →
    2 ^ Fintype.card V ≤ 2 ^ D * (univ.filter fun X ↦ f X ≠ 0).card

def LinearForms : Prop :=
  ∀ {p q D : ℕ} [Fact p.Prime] [Fact q.Prime] {V : Type} [Fintype V] [DecidableEq V],
    p ≠ q → 2*D + 1 ≤ Fintype.card V →
    ∀ (a : V → ZMod p) (g : Finset V → ZMod q), (∀ i, a i ≠ 0) →
    Degree D g → g ∅ ≠ 0 → ∃ X, g X ≠ 0 ∧ ∑ i ∈ X, a i ≠ 0

def threshold (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2*D+1
  | d+2 => 1 + (D+2)*(3*threshold D (d+1) + 2*D)

def OneTest : Prop :=
  ∀ (d D : ℕ), 1 ≤ d → threshold D d ≤ (16*(D+1))^d ∧
    ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {V : Type} [Fintype V] [DecidableEq V],
      p ≠ q → threshold D d ≤ Fintype.card V →
      ∀ (A : (Fin d → V) → ZMod p) (g : Finset (Fin d × V) → ZMod q),
        (∀ v, A (fun _ ↦ v) ≠ 0) → Degree D g → g ∅ ≠ 0 →
        ∃ z, tensor A z ≠ 0 ∧ g z ≠ 0

def grow (b : ℕ → ℕ) (d D s q : ℕ) := s * b ((q-1)*D*(1+d*s)^D)

def Tests (bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d D p q : ℕ) (qs : List ℕ), 1 ≤ d → p.Prime → q.Prime →
    (∀ r ∈ qs, Nat.Prime r) → (p :: q :: qs).Nodup →
    ∀ {V : Type} [Fintype V] [DecidableEq V],
      qs.foldl (grow (bound d) d D) (bound d D) ≤ Fintype.card V →
      ∀ (A : (Fin d → V) → ZMod p) (g : (r : ℕ) → Finset (Fin d × V) → ZMod r),
        (∀ v, A (fun _ ↦ v) ≠ 0) → (∀ r ∈ q :: qs, Degree D (g r) ∧ g r ∅ ≠ 0) →
        ∃ z, tensor A z ≠ 0 ∧ ∀ r ∈ q :: qs, g r z ≠ 0

def SeveralTests : Prop := Tests (fun d D ↦ threshold D d)
def TensorTests : Prop := Tests (fun d D ↦ (16*(D+1))^d)

end GroupOptimization.GeneralDeltaIP.AstraWalks
