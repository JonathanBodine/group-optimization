import GeneralDeltaChallenges.StarAtlas

/-! # Recovering a signed star by comparing pairs of readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {E V : Type} {N m r D k : ℕ} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {a z : E → V} {S : Set E} {T B : Finset V}

def twin (W : Space E) (e f : E) := ∀ x ∈ W, x e = x f

def agree (L : Submodule ℚ (E → ℚ)) (e f : E) := ∀ x ∈ L, x e = x f

def opposite (L : Submodule ℚ (E → ℚ)) (e f : E) := ∀ x ∈ L, x e = -x f

def related (L : Submodule ℚ (E → ℚ)) (e f : E) := agree L e f ∨ opposite L e f

def Groups : Prop :=
  ∀ {E V : Type} [Fintype E] (a z : E → V) (v : V),
    let W := sectionSpace (tension (ZMod 2) a z) (star a z v)
    ∀ e, (fun f ↦ if twin W e f then (1 : ZMod 2) else 0) ∈ W

def Transfer : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)), rho L ≤ 1 →
    (∀ e, ∃ x ∈ modTwo L, x e ≠ 0) →
    ∀ e f, twin (modTwo L) e f ↔ related L e f

def Pieces (L : Submodule ℚ (E → ℚ)) :=
  ∀ e, ∃ x ∈ L, ∀ f, if related L e f then x f = 1 ∨ x f = -1 else x f = 0

def LiftPieces : Prop :=
  ∀ {E V : Type} [Fintype E] (a z : E → V) (v : V) (L : Submodule ℚ (E → ℚ)),
    clean L (tension (ZMod 2) a z) (star a z v) → Pieces (sectionSpace L (star a z v))

end GroupOptimization.GeneralDeltaIP.StarCode
