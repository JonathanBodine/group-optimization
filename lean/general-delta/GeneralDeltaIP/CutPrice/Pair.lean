import GeneralDeltaIP.CutPrice.Compile
import GeneralDeltaIP.CutSpace.Results
import GeneralDeltaIP.ZeroExtend.Results
import GeneralDeltaIP.Minors.Descent

/-! # Admissibility of the two recursive calls -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {n D C a k : ℕ}

def glued (s : Fin n → Bool) (L R : Block n) : Duo n :=
  ⟨s, fun d ↦ if d then R else L⟩

structure Projects (X : Submodule ℚ (Fin n → ℚ)) (s : Fin n → Bool) (d : Bool)
    (B : Block n) : Prop where
  full : LinearIndependent ℚ (overQ B.T).row
  space : rowSpace B.T = Binary.padded (shore s d) (Binary.project X (shore s d))
  support : ∀ r j, s j ≠ d → B.T r j = 0

variable {s : Fin n → Bool} {X : Submodule ℚ (Fin n → ℚ)} {L R : Block n}

theorem Projects.admissible {d : Bool} {B : Block n} (h : Projects X s d B)
    (cap : rho X ≤ D) (dist : d₂ X ≤ a) (hc : rho (Binary.project X (shore s d)) ≤ C) :
    B.Ready (limited C (closeDisplay (a + Nat.log 2 D))) C := by
  have bound := (Minor.project (Minor.refl (U := X)) (shore s d)).d₂_le
    (rho_le_iff.mp cap)
  obtain ⟨same,eq⟩ := Binary.padded_eq (shore s d) (Binary.project X (shore s d))
  have hcap := (congrArg rho h.space).le.trans (same.le.trans hc)
  refine ⟨h.full,hcap,hcap,?_⟩
  exact (congrArg d₂ h.space).le.trans
    (eq.le.trans (bound.trans (Nat.add_le_add_right dist _)))

theorem glued_space (l : Projects X s false L) (r : Projects X s true R) :
    (glued s L R).space = separate X s :=
  (congrArg₂ (· ⊔ ·) l.space r.space).trans (padded_sup X s)

theorem glued_ok (l : Projects X s false L) (r : Projects X s true R)
    (cap : rho X ≤ D) (dist : d₂ X ≤ a) (hc : ∀ d, rho (Binary.project X (shore s d)) ≤ C) :
    pair C (a + Nat.log 2 D) n (separate X s) (glued s L R).input := by
  refine ⟨glued s L R,rfl,(glued_space l r).symm,?_,l.admissible cap dist (hc false),
    r.admissible cap dist (hc true)⟩
  intro d
  cases d
  · exact l.support
  exact r.support

end GroupOptimization.GeneralDeltaIP.Gain.Cut
