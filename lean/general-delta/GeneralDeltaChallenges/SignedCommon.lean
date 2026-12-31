import GeneralDeltaChallenges.SignedAlternative

/-! # A common part for all scalar coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

def Shared : Prop :=
  ∀ a k m : ℕ, 1 ≤ a → ∃ n : ℕ, ∀ {V : Type} [Fintype V]
    (G : Net V) (H : Fin a → Net V) (C : Fin n → Set V),
    (∀ β, Parallel G (H β)) → Full G C → (∀ β, ¬ Extra (H β) k) →
    ∃ X : Set V, X.ncard ≤ a*(8*k) ∧ ∃ B ⊆ Xᶜ, Closed G Xᶜ B ∧
      (∀ β, ∃ p, Balanced (H β) B p) ∧ m ≤ {i | (C i ∩ B).Nonempty}.ncard

/-- A path with one prescribed crossing remains available when both
ends lie in a path-closed part and neither branch has been touched. -/
def ClosedModel : Prop :=
  ∀ {V I : Type} (G : Net V) (C : I → Set V) (D B : Set V),
    Full G C → Closed G D B → (∀ i, C i ⊆ D) → (∀ i, (C i ∩ B).Nonempty) →
      Full G (fun i ↦ C i ∩ B)

end GroupOptimization.GeneralDeltaIP.Signed
