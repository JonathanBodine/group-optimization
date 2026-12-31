import GeneralDeltaChallenges.BrickArray
import GeneralDeltaChallenges.Width

/-! # Two reusable lower bounds for branch-width -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

def TangleWidth : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (w : ℕ) (P : Set E → Prop),
    Flag.Tangle U w P → w < branchWidth U

def Reattach : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E),
    branchWidth U ≤ branchWidth (project U Sᶜ) + S.ncard

end GroupOptimization.GeneralDeltaIP.Brick
