import GeneralDeltaChallenges.ForestJoin

/-! # A common reference from rational lifts of the normalized rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def Charts.domain (C : Charts T E) (i : View) := {e | C.R e i}

structure Common (C : Charts T E) (L : Submodule ℚ (E → ℚ)) (P : Set E) (d : ℕ) : Prop where
  kept : ∀ i, P ⊆ C.domain i
  agree : ∀ i, ∀ e ∈ P, C.old i e = C.old 0 e
  inside : ∀ i, project (rows (C.old i)) (C.domain i) ≤ project L (C.domain i)
  cost : finrank ℚ L ≤ finrank ℚ (project (rows (C.old 0)) P) + d

def Reference : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {T : Tree V} {d : ℕ} (C : Charts T E)
    (L : Submodule ℚ (E → ℚ)) (P : Set E), Common C L P d →
      ∃ B : E → V → ℚ, Charges C B d ∧ distance L (rows B) ≤ d

def Resolve : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {T : Tree V} {d : ℕ} (C : Charts T E)
    (L : Submodule ℚ (E → ℚ)) (P : Set E), Common C L P d → (∃ o, T.P o = ∅) →
      ∃ a x y, (∀ t, polarity (a t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
        distance L (rows (C.fresh a x y)) ≤ d + joinBound d

end GroupOptimization.GeneralDeltaIP.ForestLift
