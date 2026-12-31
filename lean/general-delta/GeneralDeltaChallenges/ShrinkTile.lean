import GeneralDeltaChallenges.DifferenceBlocks

/-! # Protecting a tile against deletions outside its marks -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

def ShrinkTile : Prop :=
  ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [AddCommGroup K]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {M b : ℚ} {f : Finset V → K}
    {B : Finset V} {t : Tile V I},
    Reward L F → (∀ A ∈ L, F A ≤ M) → B ∈ L → 0 ≤ b →
    Degree (Fintype.card I) f → t.Good B f → t.Offers L F B (M-b) →
    ∃ m : I → V, ∀ S ∈ L, (∀ i, m i ∉ S) →
      ∃ u : Tile V I, u.Good B f ∧ u.whole ⊆ t.whole \ S ∧
        u.Offers L F B (M - (6*(Fintype.card I : ℚ)+2)*(M-F (B \ (t.whole \ S))+b))

end GroupOptimization.GeneralDeltaIP.PolyHit
