import GeneralDeltaChallenges.RecordsGap
import GeneralDeltaChallenges.TrackRamsey

/-! # Thinning two lists with comparisons between them -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

def steady (c : Fin m → Fin m → C) (u : Fin k → Fin m) :=
  (∀ i j, c (u i) (u i) = c (u j) (u j)) ∧
  (∀ i j a b, i < j → a < b → c (u i) (u j) = c (u a) (u b))

def Thin : Prop :=
  ∀ (C : Type) [Fintype C] (k : ℕ), ∃ m : ℕ, ∀ c : Fin m → Fin m → C,
    ∃ u : Fin k ↪o Fin m, steady c u

def ThinBoth : Prop :=
  ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (k l : ℕ), 1 ≤ l →
    ∃ m n : ℕ, ∀ (a : Fin m → Fin m → A) (b : Fin n → Fin n → B)
      (c : Fin m → Fin n → C),
    ∃ (u : Fin k ↪o Fin m) (v : Fin l ↪o Fin n), steady a u ∧ steady b v ∧
      ∀ i j i' j', c (u i) (v j) = c (u i') (v j')

end GroupOptimization.GeneralDeltaIP.Records
