import GeneralDeltaChallenges.StarCode

/-! # Fixing signs without choosing an elimination order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {E V : Type} {N m r D k : ℕ} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {a z : E → V} {S : Set E} {T B : Finset V}

variable [LinearOrder E]

def first (L : Submodule ℚ (E → ℚ)) (e f : E) :=
  related L e f ∧ ∀ j, related L e j → f ≤ j

def sign (L : Submodule ℚ (E → ℚ)) (e : E) : ℚ :=
  if ∃ f, first L e f ∧ agree L e f then 1 else -1

def Assemble : Prop :=
  ∀ {E : Type} [Fintype E] [LinearOrder E] (L : Submodule ℚ (E → ℚ)),
    Pieces L → sign L ∈ L

def Recover : Prop :=
  ∀ {E V : Type} [Fintype E] [LinearOrder E] (a z : E → V) (v : V)
    (L : Submodule ℚ (E → ℚ)), clean L (tension (ZMod 2) a z) (star a z v) →
    sign (sectionSpace L (star a z v)) ∈ sectionSpace L (star a z v)

end GroupOptimization.GeneralDeltaIP.StarCode
