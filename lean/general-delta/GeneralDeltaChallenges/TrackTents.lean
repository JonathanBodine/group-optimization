import GeneralDeltaChallenges.TrackSteer

/-! # Bounded integer offsets for rectangular partitions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

def close (d x y : ℕ) := x ≤ y + d ∧ y ≤ x + d

def within (d x y u v : ℕ) := close d x u ∧ close d y v

def slope (b : ℕ) (f : ℕ → ℕ → ℕ) :=
  (∀ x y, f x y ≤ b) ∧
  ∀ x y x' y', within 1 x y x' y' → close 1 (f x y) (f x' y')

def Spread (u v : R → ℕ) (b : ℕ) :=
  ∀ i j, within b (u i) (v i) (u j) (v j) → i = j

def Tents : Prop :=
  ∀ {R : Type} [Fintype R] (b : ℕ) (u v t : R → ℕ), Spread u v (b+2) →
    (∀ i, 0 < t i ∧ t i ≤ b) →
      ∃ f : (R → Bool) → ℕ → ℕ → ℕ, (∀ c, slope b (f c)) ∧
      (∀ c i, f c (u i) (v i) = if c i then t i else t i - 1) ∧
      (∀ c i x y, within 1 x y (u i) (v i) → (x ≠ u i ∨ y ≠ v i) →
        f c x y = t i - 1) ∧
      ∀ c c' x y, (∀ i, x = u i → y = v i → c i = c' i) → f c x y = f c' x y

def band (p b : ℕ) (f : ℕ → ℕ → ℕ) (x y : ℕ) := min p ((x + f x y)/8 - b)

def BandShape : Prop :=
  ∀ b p (f : ℕ → ℕ → ℕ), slope b f →
    (∀ y, Monotone (fun x ↦ band p b f x y)) ∧
    (∀ i ≤ p, ∀ y, ∃ x, 2 ≤ x ∧ x ≤ 8*(i+b)+2 ∧
      ∀ a c, x ≤ a → a ≤ x+1 → y ≤ c → c ≤ y+1 → band p b f a c = i)

def BandGrid : Prop :=
  ∀ m n p b (f : ℕ → ℕ → ℕ), 8*(p+b)+4 ≤ m → slope b f → Bands m n p (band p b f)

end GroupOptimization.GeneralDeltaIP.Tracks
