import GeneralDeltaChallenges.GroupLift

/-! # Transversals for bounded-degree labels in finite abelian groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

def HitAt (H : Type) [AddCommGroup H] (d t : ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {f : Finset V → H},
    Reward L F → Degree d f → (∀ X ∈ L, f X = f ∅ → F X ≤ 0) →
    ∃ P : Finset V, P.card ≤ t ∧ ∀ X ∈ L, Disjoint X P → F X ≤ 0

def PolynomialHits : Prop :=
  ∀ (g d : ℕ), ∃ t : ℕ, ∀ (H : Type) [AddCommGroup H] [Fintype H],
    Fintype.card H ≤ g → HitAt H d t

def ReturnAll : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (e : ℕ), PositiveReturn G e

end GroupOptimization.GeneralDeltaIP.PolyHit
