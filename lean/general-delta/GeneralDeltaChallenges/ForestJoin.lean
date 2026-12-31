import GeneralDeltaChallenges.ForestCodes

/-! # One signed matrix on the union of the three domains -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def colSpan (F : E → V → ℚ) := Submodule.span ℚ (Set.range F)
def rows (F : E → V → ℚ) := StarRepair.generated (fun v e ↦ F e v)

def Charts.old (C : Charts T E) (i : View) (e : E) :=
  column T (C.A i) (C.u e) (C.v e) (C.a e i) (C.b e i)

def Charts.fresh (C : Charts T E) (a : V → ℚ) (x y : E → ℚ) (e : E) :=
  column T a (C.u e) (C.v e) (x e) (y e)

def Charges (C : Charts T E) (B : E → V → ℚ) (d : ℕ) :=
  ∀ i, finrank ℚ (colSpan (fun e ↦ if C.R e i then C.old i e - B e else 0)) ≤ d

def joinBound (d : ℕ) := 3 * (2 * (4 * codeCount (2*d) + 1) + d)

def Control : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ}
    (T : Tree V) (C : Charts T E) (B : E → V → ℚ), Charges C B d →
    C.Close (2*d)

def Joint : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ}
    (T : Tree V) (C : Charts T E) (B : E → V → ℚ),
    (∃ o, T.P o = ∅) → Charges C B d →
    ∃ a x y, (∀ t, polarity (a t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
      finrank ℚ (colSpan (C.fresh a x y - B)) ≤ joinBound d

end GroupOptimization.GeneralDeltaIP.ForestLift
