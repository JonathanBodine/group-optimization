import GeneralDeltaChallenges.TrackMarks

/-! # Moving separated vertices of a subdivided wall -/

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

def Raise : Prop :=
  ∀ {R : Type} (r : ℕ) (D : Link r → ℕ) (x : R → Mark D)
    (X : (R → Bool) → Site r → ℕ) (f : ℕ → ℕ → ℕ) (w : R → ℕ),
    MatchEnds (lo r) (hi r) D x X (fun i b ↦ leftSlot (owner D (x i)) + if b then 0 else 1) →
    (∀ i u v, within 1 u v (leftSlot (owner D (x i))) (height (owner D (x i))) → f v u = w i) →
    MatchEnds (lo r) (hi r) D x (fun b P ↦ (X b P, f (height P) (X b P)))
      (fun i b ↦ (leftSlot (owner D (x i)) + if b then 0 else 1,w i))

def Placed (a z : E → V) (m n : ℕ) (x : R → V) (u v : R → ℕ) :=
  ∃ F : (R → Bool) → V → ℕ × ℕ,
    (∀ b, Mesh a z m n (Prod.fst ∘ F b) (Prod.snd ∘ F b)) ∧
    (∀ b y, y ∉ Set.range x → F b y = F (fun _ ↦ false) y) ∧
    ∀ b i, F b (x i) = (u i + if b i then 0 else 1, v i)

def JoinLanes : Prop :=
  ∀ {E V R J : Type} [Fintype R] [Fintype J] (a z : E → V) (m n : ℕ)
    (x : R → V) (g : R → J) (u v : R → ℕ), 0 < n → 2*Fintype.card J ≤ m →
    (∀ i, 2*Fintype.card J ≤ u i ∧ u i + 2*Fintype.card J ≤ m ∧ 0 < v i ∧ v i ≤ n) →
    Spaced v (4*Fintype.card J + 2) → Placed a z m n x u v → Movable a z x g

def Arrange : Prop :=
  ∀ {R : Type} [Fintype R] (r h : ℕ) (D : Link r → ℕ) (x : R → Mark D),
    Fintype.card R ≤ h → 2*margin h ≤ r → Clear D x (margin h) →
    ∃ w : R → ℕ, Spaced w (4*h+2) ∧ (∀ i, 0 < w i ∧ w i ≤ count r h) ∧
      Placed (source (lo r) D) (target (hi r) D) (width r) (count r h)
        x (leftSlot ∘ owner D ∘ x) w

def WallMobile : Prop :=
  ∀ (r h : ℕ) (D : Link r → ℕ) (T : Set (Mark D)),
    2*margin h ≤ r → (∀ v ∈ T, inside (owner D v) (margin h)) →
    Apart (owner D) (far (margin h)) T →
      Mobile (source (lo r) D) (target (hi r) D) T h

end GroupOptimization.GeneralDeltaIP.Tracks
