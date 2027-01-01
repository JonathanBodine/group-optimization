import GeneralDeltaChallenges.BorderArcs
import GeneralDeltaChallenges.BorderDiagonal

/-! # D.27 and D.32. Repeated bordered blocks -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Relations Border Module

/-- Right multiplication by Q = (B₀+B₊)⁻¹(B₀+B₋) is specified by its action
on arbitrary words multiplied by B₀+B₊. We need no inverse for B₀+B₋. -/
def Toeplitz : Prop :=
  ∀ {R S T : Type} [Fintype R] [Nonempty R] (B : Band R R S T)
    (Q : Module.End (ZMod 2) (Bits R)) (t : ℕ), 0 < t → detects (rise B) →
    (∀ x, Q (evaluate (rise B) x) = evaluate (fall B) x) →
    (∑ i : Fin t, Q ^ (i.val : ℕ)) = 0 → obstruction (tile B t)

/-- A differing value above and below the bracket determines the unique
direction by its comparison with the central entry. -/
def Bracketing : Prop :=
  ∀ {R C S T : Type} (B : Band R C S T) (i : R) (j : C),
    B.upper i j ≠ B.lower i j →
    (rise B i j = 1 ↔ B.middle.entry i j = B.lower i j) ∧
    (fall B i j = 1 ↔ B.middle.entry i j = B.upper i j)

def Responses : Prop := Toeplitz ∧ Acyclic ∧ Ferrers

end GroupOptimization.GeneralDeltaIP.Astra.Disk
