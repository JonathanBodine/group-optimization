import GeneralDeltaChallenges.ShrinkTile
import GeneralDeltaChallenges.RemovalSum

/-! # Shrinking disjoint tiles under one deletion budget -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

def tax (d : ℕ) := 6*d+2

def ShrinkStock : Prop :=
  ∀ {V K G : Type} [DecidableEq V] [AddCommGroup K] [AddCommGroup G]
    {m d : ℕ} {L : Finset (Finset V)} {F : Finset V → ℚ} {M b : ℚ}
    {f : Finset V → K} {g : Finset V → G} {B : Finset V} {t : Fin m → Tile V (Fin d)},
    Reward L F → (∀ A ∈ L, F A ≤ M) → 0 ≤ b → Degree d f → Stock L F f g B t (M-b) →
    ∃ P : Finset V, P.card ≤ m*d ∧ ∀ S ∈ L, Disjoint S P →
      ∃ (u : Fin m → Tile V (Fin d)) (h : Fin m → ℚ),
        (∀ i, 0 ≤ h i) ∧ (∑ i, h i) ≤ (m:ℚ)*b + (M - F (B ∩ S)) ∧
        (∀ i j, i ≠ j → Disjoint (u i).whole (u j).whole) ∧ (∀ i, (u i).Good B f) ∧
        (∀ i, Disjoint (u i).whole S) ∧ (∀ i, (u i).Offers L F B (M - (tax d:ℚ)*(h i+b)))

end GroupOptimization.GeneralDeltaIP.PolyHit
