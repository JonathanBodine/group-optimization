import GeneralDeltaChallenges.AstraDiskLocal
import GeneralDeltaChallenges.AstraDiskSpokes
import Mathlib.Data.ZMod.Basic

/-! # Plane gradients and sums over face sides (D.50) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E : Type}

structure Drawing (a b : E → Plane) (J : E → Set Plane) (W : Set Plane) : Prop where
  finite : W.Finite
  edge : ∀ e, PTrace (OnePoint.some '' J e) ∧ Arc (a e) (b e) (OnePoint.some '' J e)
  vertices : ∀ e, W ∩ J e = {a e,b e}
  meet : ∀ e f, e ≠ f → J e ∩ J f ⊆ W

def drawn (J : E → Set Plane) (W : Set Plane) := W ∪ ⋃ e, J e

/-- Sides are computed from actual components of the complement in the
plane chart, so isolated vertices are included. -/
def TwoFaces (J : E → Set Plane) (W : Set Plane) (L R : E → Set Plane) :=
  ∀ e, ∀ p ∈ J e \ W, sides (drawn J W) p = {L e,R e}

def Gradient (a b : E → Plane) (x : E → ZMod 2) :=
  ∃ h : Plane → ZMod 2, ∀ e, x e = h (a e) + h (b e)

def FaceEquations [Fintype E] (L R : E → Set Plane) (x : E → ZMod 2) :=
  ∀ F : Set Plane, ∑ e, ((if L e = F then x e else 0) +
    (if R e = F then x e else 0)) = 0

def PlaneDuality : Prop :=
  ∀ {E : Type} [Fintype E] {a b : E → Plane} {J : E → Set Plane} {W : Set Plane},
    Drawing a b J W → (∃ L R, TwoFaces J W L R) ∧
      ∀ L R, TwoFaces J W L R → ∀ x, Gradient a b x ↔ FaceEquations L R x

def firstEnd (a b : E → Plane) (i : E × Bool) := if i.2 then b i.1 else a i.1

/-- Splitting once at a private interior point models arbitrary loops and
digons. Both halves have the same unordered sides, even at the split
point, which is an interior point of the original edge. -/
def PlaneGradients : Prop :=
  ∀ {E : Type} [Fintype E] {a b m : E → Plane} {J : E × Bool → Set Plane} {W : Set Plane},
    Injective m → (∀ e, a e ∉ range m ∧ b e ∉ range m) →
    Drawing (firstEnd a b) (m ∘ Prod.fst) J W →
      ∃ L R : E → Set Plane,
        (∀ e, ∀ p ∈ (J (e,false) ∪ J (e,true)) \ {a e,b e},
          sides (drawn J W) p = {L e,R e}) ∧
        ∀ x, Gradient a b x ↔ FaceEquations L R x

end GroupOptimization.GeneralDeltaIP.Astra.Disk
