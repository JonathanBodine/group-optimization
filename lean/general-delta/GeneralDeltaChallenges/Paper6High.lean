import GeneralDeltaChallenges.Paper6NetworkCode

/-! # The clique construction with at least four sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor PortMap
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open PathTest (points)
open scoped Classical

def HighCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {h m n : Ω → ℕ}
    {B : ∀ i, Input (h i) (m i) (n i)},
    BitData src (fun i ↦ (B i).data) → (∀ i, (B i).Ready) →
    (∀ i, 3 ≤ m i) →
    ∃ (v : Ω → ℕ) (R : ∀ i, Network (m i) (n i) (v i)),
      BitData src (fun i ↦ (R i).data) ∧ ∀ i, (R i).Valid (B i)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
