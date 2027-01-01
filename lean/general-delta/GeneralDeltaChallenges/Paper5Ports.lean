import GeneralDeltaChallenges.FlowEqualityPorts

/-! # Lemma 5.4, port-walk gains after deletion

Use the existing leaf convention. Represent a port by a new, distinct
degree-one vertex with its incident signed edge carrying the port gain.
Unused slots in the shorter list are isolated leaves. An open word uses a
port exactly when it uses this edge. Each passage starts at a leaf's outgoing
state and ends at a leaf's incoming state, including the two port gains.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

/-- Each active leaf has a single neighbor, an original vertex. -/
def Attached (f : I → Dart V) (τ : Terminals V w) : Prop :=
  ∀ z x y, (directed f).Adj (τ z) x → (directed f).Adj (τ z) y →
    x.1 = y.1 ∧ x.1 ∉ Set.range (fun j ↦ (τ j).1)

/-- The end classes and total gain of a passage. Walks and ports may repeat. -/
abbrev Entry (G : Type) := Bool × Bool × G

def Balanced (L : List (Entry G)) : Prop :=
  (L.filter fun z ↦ z.1 && z.2.1).length = (L.filter fun z ↦ !z.1 && !z.2.1).length

def Present (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (X : Finset V)
    (L : List (Entry G)) : Prop :=
  ∀ z ∈ L, Passage f γ τ X z.1 z.2.1 z.2.2

/-- Equal port counts and at most 2(m-1) of each in the missing-gain
hypothesis. The output deletes only original physical sites. -/
def Ports : Prop :=
  ∀ k m : ℕ, 2 ≤ m → ∃ b : ℕ,
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
      {w : ℕ} (f : I → Dart V) (γ : I → G) (τ : Terminals V w),
      Fintype.card G = m → (lift (Set.range f)).Pack univ k → Separated τ → Leaves f τ →
      Attached f τ → (∃ ρ, ¬OpenWord f γ τ (m-1) ρ) →
      ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ b ∧
        (∀ z, (τ z).1 ∉ X) ∧ H ≠ ⊤ ∧
        ∀ L : List (Entry G), Balanced L → Present f γ τ X L →
          (L.map (fun z ↦ z.2.2)).sum ∈ H

end GroupOptimization.GeneralDeltaIP.Paper.S5
