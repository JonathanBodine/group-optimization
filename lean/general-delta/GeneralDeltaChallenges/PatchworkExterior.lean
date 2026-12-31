import GeneralDeltaChallenges.PortCutLocal

/-! # Grounding the exterior of a row of squares -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

def hood (r x y n k : ℕ) : Set (Site r) :=
  {P | x ≤ col P + (k+5) ∧ col P < x + n + (k+5) ∧
       y ≤ row P + (k+5) ∧ row P < y + n + (k+5)}

def pathsAt (D : Link r → ℕ) (X : Set (Site r)) : Set (Steps D) :=
  {e | lo r e.1 ∈ X}

def Exterior : Prop :=
  ∀ {I : Type} (r k y n : ℕ) (D : Link r → ℕ) (x : I → ℕ) (o : Site r),
    10 ≤ r → remote o → (∀ i, room r (x i) y n) →
    ∀ u : Bits (Mark D), u (.inl o) = 0 →
    (∀ e, e ∉ ⋃ i, pathsAt D (square r (x i) y n) →
      diff (ZMod 2) (source (lo r) D) (target (hi r) D) u e = 0) →
    ∀ v, v ∉ ⋃ i, owner D ⁻¹' hood r (x i) y n k → u v = 0

end GroupOptimization.GeneralDeltaIP.Patchwork
