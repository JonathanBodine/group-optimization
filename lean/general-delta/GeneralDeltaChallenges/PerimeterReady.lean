import GeneralDeltaChallenges.PerimeterPlace

/-! # The geometric alternative for large separated sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

def stripWidth (h : ℕ) := margin h + 4
def spacing (h : ℕ) := guarding h (stripWidth h + 6)

def usable (r h : ℕ) : Set (Site r) :=
  {P | ∀ e, depth e P + 2 ≤ stripWidth h → 12 ≤ along e P ∧ along e P + 12 ≤ length r e}

def deep (r h : ℕ) : Set (Site r) := {P | inside P (2*spacing h)}

def ratio (n k : ℕ) := n + Fintype.card Side * (2*k)

def Thresholds : Prop :=
  ∀ (h r : ℕ), 2*spacing h ≤ r →
    2*margin h ≤ r ∧ 4 ≤ stripWidth h ∧ stripWidth h + 10 ≤ r ∧
    stripWidth h + 12 ≤ spacing h ∧ margin h ≤ spacing h

def Region : Prop :=
  ∀ (r h : ℕ), 2*spacing h ≤ r → ∀ P : Site r,
    (P ∈ TableRegion.neighborhood (far (spacing h)) (deep r h) → inside P (spacing h)) ∧
    (¬inside P (margin h) → ∃ e, depth e P + 2 ≤ stripWidth h)

def Long : Prop :=
  ∀ (r h : ℕ), 2*spacing h ≤ r → ∀ e (P Q : Site r),
    depth e P + 2 ≤ stripWidth h → depth e Q + 2 ≤ stripWidth h →
    ¬ far (spacing h) P Q → Gap (along e P) (along e Q) 12

def SideChoice : Prop :=
  ∀ (r h n k : ℕ) (D : Link r → ℕ) (Y : Set (Mark D)), 2*spacing h ≤ r →
    ratio n k < Y.ncard → {v ∈ Y | inside (owner D v) (margin h)}.ncard ≤ n →
    ∃ e, 2*k ≤ {v ∈ Y | depth e (owner D v) + 2 ≤ stripWidth h}.ncard

def WallReady : Prop :=
  ∀ (r h n k : ℕ) (D : Link r → ℕ), 2*spacing h ≤ r →
    Ready (source (lo r) D) (target (hi r) D) (owner D) (usable r h) (deep r h)
      (far (spacing h)) h n k (ratio n k)

end GroupOptimization.GeneralDeltaIP.Perimeter
