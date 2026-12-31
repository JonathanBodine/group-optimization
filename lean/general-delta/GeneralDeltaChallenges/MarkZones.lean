import GeneralDeltaChallenges.MarkFan

/-! # Grouping homogeneous triples into disjoint path intervals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {s d m n : ℕ}

def Interval (m : ℕ) (I : Set ℕ) : Prop :=
  I ⊆ Set.Iio m ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ z, x ≤ z → z ≤ y → z ∈ I

def Tripod (d : ℕ) (g : Fin 3 → Fin 3 → ℕ) (Z : Fin 3 → Set ℕ) : Prop :=
  d = 3 ∧ ∀ j, g 1 j ∈ Z 0

def Parallel (d : ℕ) (g : Fin 3 → Fin 3 → ℕ) (Z : Fin 3 → Set ℕ) : Prop :=
  ∀ i j, j.val < d → g i j ∈ Z j

def Flanked (d : ℕ) (g : Fin 3 → Fin 3 → ℕ) (Z : Fin 3 → Set ℕ) : Prop :=
  ∃ a b c : Fin 3, a < b ∧ a ≠ c ∧ b ≠ c ∧ b.val < d ∧
    g 0 b < g 1 a ∧ g 1 b < g 2 a ∧
    (∀ i, g i a ∈ Z 0 ∧ g i b ∈ Z 0) ∧ (c.val < d → ∀ i, g i c ∈ Z 1)

structure Zones (f : Fin s → Fin 3 → ℕ) (d m n : ℕ)
    (q : Fin n → Fin 3 → Fin s) (Z : Fin n → Fin 3 → Set ℕ) : Prop where
  inj : Injective (Function.uncurry q)
  interval : ∀ i j, Interval m (Z i j)
  sep : ∀ i j k l, (i,j) ≠ (k,l) → Disjoint (Z i j) (Z k l)
  plan : ∀ i, Tripod d (f ∘ q i) (Z i) ∨ Parallel d (f ∘ q i) (Z i) ∨ Flanked d (f ∘ q i) (Z i)

def FindZones : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∃ s : ℕ, 3 ≤ s ∧
    ∀ (d m : ℕ) (f : Fin s → Fin 3 → ℕ), Positions s d m f →
      ∃ q Z, Zones f d m n q Z

end GroupOptimization.GeneralDeltaIP.Mark
