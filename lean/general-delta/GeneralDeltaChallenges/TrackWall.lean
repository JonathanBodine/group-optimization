import GeneralDeltaChallenges.TrackHeights
import GeneralDeltaChallenges.WallGeometry

/-! # Coordinate operations on the elementary wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

def col (v : Site r) := v.val.1.val
def row (v : Site r) := v.val.2.val

def Point (r x y : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ 2*r ∧ 1 ≤ y ∧ y ≤ r ∧ ¬ (x = 1 ∧ y = 1) ∧
    ¬ (y = r ∧ x = (if r % 2 = 0 then 1 else 2*r))

def WallPoints : Prop :=
  ∀ (r : ℕ),
    (∀ P : Site r, Point r (col P) (row P)) ∧
    (∀ x y, Point r x y → ∃ P : Site r, col P = x ∧ row P = y) ∧
    ∀ P Q : Site r, col P = col Q → row P = row Q → P = Q

def WallSteps : Prop :=
  ∀ (r : ℕ) (P Q : Site r), (∃ e, lo r e = P ∧ hi r e = Q) ↔
    (col P + 1 = col Q ∧ row P = row Q) ∨
    (col P = col Q ∧ row P + 1 = row Q ∧ (col P + row P)%2 = 1)

def WallLine : Prop :=
  ∀ r (P Q : Site r) (S : Set (Site r)) (w : Bits (Site r)), row P = row Q →
    (∀ T : Site r, row T = row P → min (col P) (col Q) ≤ col T →
      col T ≤ max (col P) (col Q) → T ∈ S) →
    (∀ e, lo r e ∈ S → hi r e ∈ S → w (lo r e) = w (hi r e)) → w P = w Q

def WallMesh : Prop :=
  ∀ (r m b : ℕ) (f : ℕ → ℕ → ℕ), 2 ≤ r → 8*(m+b)+4 ≤ 2*r → slope b f →
    Mesh (lo r) (hi r) m (r-1)
      (fun P ↦ band m b f (col P) (row P)) (fun P ↦ row P - 1)

end GroupOptimization.GeneralDeltaIP.Tracks
