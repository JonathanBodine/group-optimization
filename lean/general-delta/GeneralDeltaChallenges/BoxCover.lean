import GeneralDeltaChallenges.BoxStep

/-! # Keeping a small set of outward bounds and recovering a nearby optimum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Box

open Clause (Literal)

def Retain : Prop :=
  ∀ {V H : Type} [Fintype V] [AddCommGroup H] [Fintype H] (C : System V)
    (w : V → ℤ) (l : V → H) (x t : V → ℤ), wins C w l x →
    best C (allLimits x) w (grid t) →
    ∃ P : Finset (Literal V), P.card ≤ 12 * (Fintype.card H - 1) ∧
      best C (limits C x P) w (grid t)

def Cover : Prop :=
  ∀ {n : ℕ} {H : Type} [AddCommGroup H] [Fintype H] (C : System (Fin n))
    (w : Fin n → ℤ) (l : Fin n → H) (x : Fin n → ℤ), separates C.k w →
    wins C w l x → (∃ z, best C (allLimits x) w z) →
    ∃ P : Finset (Literal (Fin n)), P.card ≤ 12 * (Fintype.card H - 1) ∧
      ∀ t, best C (limits C x P) w (grid t) → ∀ i, |t i - 2 * x i| ≤ 1

end Box

end GroupOptimization.GeneralDeltaIP.Stable
