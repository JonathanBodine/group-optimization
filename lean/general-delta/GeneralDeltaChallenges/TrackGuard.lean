import GeneralDeltaChallenges.TrackMobile

/-! # Keeping an exterior set at ground while switching the interior -/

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

def Grounded (a z : E → V) (S : Set V) (x : R → V) (g : R → J) :=
  ∃ t : V → Option J, ∀ b : R → Bool, ∃ t' : V → Option J,
    Star a z t' ∧ (∀ v ∈ S, t' v = none) ∧
    (∀ v, v ∉ Set.range x → t' v = t v) ∧ ∀ i, t' (x i) = if b i then some (g i) else none

def Guard (a z : E → V) (X S : Set V) (h : ℕ) :=
  ∀ {R J : Type} [Fintype R] [Fintype J],
    Fintype.card R + Fintype.card J ≤ h → ∀ (x : R → V) (g : R → J),
      Injective x → Set.range x ⊆ X → Grounded a z S x g

def safeLabel [Fintype J] (n i j : ℕ) : Option J :=
  if j < n then bridgeTo i j else none

def SafeTeeth : Prop :=
  ∀ {V E J : Type} [Fintype J] (a z : E → V) (n : ℕ) (X Y : V → ℕ),
    Mesh a z (2 * Fintype.card J) n X Y → 2 ≤ n →
    Star a z (fun v ↦ safeLabel (J := J) n (X v) (Y v)) ∧
    ∀ (l : J) (j : ℕ), 0 < j → j < n → safeLabel n (lane l) j = some l ∧
      safeLabel (J := J) n (lane l + 1) j = none

def Periphery (m n d : ℕ) (z : ℕ × ℕ) :=
  z.1 ≤ d ∨ m ≤ z.1+d ∨ z.2 ≤ d ∨ n ≤ z.2+d

def SafePlaced (a z : E → V) (m n d : ℕ) (S : Set V) (x : R → V) (u v : R → ℕ) :=
  ∃ F : (R → Bool) → V → ℕ × ℕ,
    (∀ b, Mesh a z m n (Prod.fst ∘ F b) (Prod.snd ∘ F b)) ∧
    (∀ b y, y ∉ Set.range x → F b y = F (fun _ ↦ false) y) ∧
    (∀ b i, F b (x i) = (u i + if b i then 0 else 1, v i)) ∧
    ∀ b y, y ∈ S → Periphery m n d (F b y)

def Trim : Prop :=
  ∀ {E V R : Type} (a z : E → V) (m n d : ℕ) (S : Set V)
    (x : R → V) (u v : R → ℕ), 2*d ≤ m → 2*d ≤ n →
    (∀ i, d ≤ u i ∧ u i + 1 + d ≤ m ∧ d ≤ v i ∧ v i + d ≤ n) →
    SafePlaced a z m n d S x u v →
      SafePlaced a z (m - 2*d) (n - 2*d) 0 S x (fun i ↦ u i - d) (fun i ↦ v i - d)

def GroundLanes : Prop :=
  ∀ {E V R J : Type} [Fintype R] [Fintype J] (a z : E → V) (m n : ℕ)
    (S : Set V) (x : R → V) (g : R → J) (u v : R → ℕ), 2 ≤ n → 2*Fintype.card J ≤ m →
    (∀ i, 2*Fintype.card J ≤ u i ∧ u i + 2*Fintype.card J ≤ m ∧ 0 < v i ∧ v i < n) →
    Spaced v (4*Fintype.card J + 2) → SafePlaced a z m n 0 S x u v → Grounded a z S x g

end GroupOptimization.GeneralDeltaIP.Tracks
