import GeneralDeltaChallenges.ProtectValue

/-! # Cumulative sums along a finite preorder -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

def cone {V : Type} (r : V → V → Prop) (D : Finset V) (v : V) : Finset V :=
  D.filter fun x ↦ r x v

def cell {V : Type} (r : V → V → Prop) (D : Finset V) (v : V) : Finset V :=
  D.filter fun x ↦ r x v ∧ r v x

/-- A nonzero value on a tuple of equivalence classes can be detected
on a tuple of principal lower sets within the respective domains. -/
def Cumulative : Prop :=
  ∀ {I V K : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [AddCommGroup K]
    (T : (I → Finset V) → K), SeparateSum T →
    ∀ (D : I → Finset V) (r : V → V → Prop),
      (∀ x, r x x) → (∀ ⦃x y z⦄, r x y → r y z → r x z) →
      ∀ u : I → V, (∀ i, u i ∈ D i) → T (fun i ↦ cell r (D i) (u i)) ≠ 0 →
      ∃ v : I → V, (∀ i, v i ∈ D i ∧ r (v i) (u i)) ∧ T (fun i ↦ cone r (D i) (v i)) ≠ 0

end GroupOptimization.GeneralDeltaIP.PolyHit
