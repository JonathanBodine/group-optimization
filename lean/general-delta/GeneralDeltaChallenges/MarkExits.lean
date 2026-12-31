import GeneralDeltaChallenges.MarkPool

/-! # Exits from the sampled pieces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

def exits (G : Ends ι V) (Y L : Set ι) := border G (Y ∪ L) \ border G Y

def sample (Y : Set ι) (L : C → Set ι) (T : Finset C) := Y ∪ ⋃ c ∈ T, L c

structure Exits (G : Ends ι V) (s d : ℕ) (Y : Set ι) (T : Finset C)
    (L : C → Set ι) : Prop where
  many : s * (width G Y + 1) ≤ T.card
  count : ∀ c ∈ T, (exits G Y (L c)).ncard = d
  contact : ∀ c ∈ T, exits G Y (L c) ⊆ touches G (L c)
  apart : ∀ c ∈ T, ∀ b ∈ T, c ≠ b → touches G (L c) ∩ touches G (L b) ⊆ border G Y
  free : ∀ A ⊆ T, A.card ≤ s → ∀ c ∈ A, exits G Y (L c) ⊆ border G (sample Y L A)

def SelectExits : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V] (G : Ends ι V)
    (e : C → Fin 3 → ι) (s d : ℕ) (Y : Set ι) (F : Finset C) (L : C → Set ι),
    3 ≤ s → 2 * (allowance s + s) ≤ Fintype.card C → Pool G e s d Y F L →
      ∃ T ⊆ F, Exits G s d Y T L

end GroupOptimization.GeneralDeltaIP.Mark
