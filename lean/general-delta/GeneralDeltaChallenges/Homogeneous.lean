import Mathlib.Data.Finset.Card

namespace GroupOptimization.GeneralDeltaIP.PolyHit

def Homogeneous : Prop :=
  ∀ d c m : ℕ, ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
    ∀ f : Finset V → Fin c, ∃ T ⊆ S, T.card = m ∧
      ∀ A ⊆ T, ∀ B ⊆ T, A.card = B.card → A.card ≤ d → f A = f B

end GroupOptimization.GeneralDeltaIP.PolyHit
