import GeneralDeltaChallenges.TrackGuard

/-! # Placing the outer rows and columns in a prescribed ground set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

def fringe (D : Link r → ℕ) (d : ℕ) : Set (Mark D) := {y | ¬ inside (owner D y) d}

def SafeArrange : Prop :=
  ∀ {R : Type} [Fintype R] (r h d : ℕ) (D : Link r → ℕ) (x : R → Mark D),
    d ≤ h → Fintype.card R ≤ h → 2*margin h ≤ r → Clear D x (margin h) →
    ∃ w : R → ℕ, Spaced w (4*h+2) ∧ (∀ i, d < w i ∧ w i+d < count r h) ∧
      SafePlaced (source (lo r) D) (target (hi r) D) (width r) (count r h)
        d (fringe D d) x (leftSlot ∘ owner D ∘ x) w

def guarding (h d : ℕ) := margin (h+d+1)

def WallGuard : Prop :=
  ∀ (r h d : ℕ) (D : Link r → ℕ) (T : Set (Mark D)),
    2*guarding h d ≤ r → (∀ v ∈ T, inside (owner D v) (guarding h d)) →
    Apart (owner D) (far (guarding h d)) T →
      Guard (source (lo r) D) (target (hi r) D) T (fringe D d) h

def MeasuredHeights : Prop :=
  ∀ {R : Type} [Fintype R] (h m n p d : ℕ) (u v : R → ℕ), Fintype.card R ≤ h →
    8*(p+peak h d)+4 ≤ n →
    (∀ i, 8*(peak h d+1) ≤ v i ∧ v i + 8*(peak h d+1) ≤ 8*p) →
    Spread u v (peak h d + 2) →
      ∃ f w, Bands n m p f ∧ (∃ g, slope (peak h d) g ∧ f = band p (peak h d) g) ∧ Spaced w d ∧
      ∀ i, 0 < w i ∧ w i ≤ p ∧
        ∀ x y, within 1 x y (u i) (v i) → f y x = w i

def MeasuredSlots : Prop :=
  ∀ {R : Type} [Fintype R] (r : ℕ) (D : Link r → ℕ) (x : R → Mark D),
    2 ≤ r → 8*(width r + 16)+4 ≤ 2*r → Clear D x 160 →
    (∀ i, leftSlot (owner D (x i)) + 1 ≤ width r) →
    ∃ X : (R → Bool) → Site r → ℕ,
      (∀ b, Mesh (lo r) (hi r) (width r) (r-1) (X b) height) ∧
      (∀ b, ∃ g, slope 16 g ∧ X b = fun P ↦ band (width r) 16 g (col P) (row P)) ∧
      MatchEnds (lo r) (hi r) D x X (fun i b ↦ leftSlot (owner D (x i)) + if b then 0 else 1)

end GroupOptimization.GeneralDeltaIP.Tracks
