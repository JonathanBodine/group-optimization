import GeneralDeltaChallenges.PrefixSplits

/-! # Repeated corrections to three adjacent prefixes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J K X Y E M F : Type} {d k m n p r s t l b : ℕ}

def initial (n k : ℕ) : Bits (Fin (n+1)) := fun i ↦ if i.val < k then 1 else 0

def spaced (v : Fin 11 → Fin n) :=
  ∀ i j, i < j → (v i).val + 1 < (v j).val

def row (v : Fin 11 → Fin n) (T : Fin 3 → Bits (Fin (n+1))) (i : Fin 11) (d : Fin 3) :=
  initial n ((v i).val + d.val) + T d

structure Sample (A : Set (Bits (Fin (n+1)))) (v : Fin 11 → Fin n)
    (T : Fin 3 → Bits (Fin (n+1))) : Prop where
  gap : spaced v
  base : ∀ i d, T d (v i).castSucc = 0
  mem : ∀ i d, row v T i d ∈ A

def SameTemplate : Prop :=
  ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))) (v : Fin 11 → Fin n)
    (T : Fin 3 → Bits (Fin (n+1))), family A → Sample A v T → ∀ d e, T d = T e

def Central : Prop :=
  ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))) (v : Fin 11 → Fin n)
    (T : Fin 3 → Bits (Fin (n+1))), family A → Sample A v T →
    witnessed A (v 5).castSucc (v 5).succ

def Prefixes (A : Set (Bits (Fin (n+1)))) (k : ℕ) :=
  ∃ B : Set (Bits (Fin (n+1))), B.ncard ≤ 2^k ∧
    ∀ c : Fin (n+2), ∃ y ∈ B, initial n c.val + y ∈ A

def closed (A : Set (Bits I)) := ∀ u ∈ A, ∀ b : ZMod 2, (fun i ↦ u i + b) ∈ A

def exceptions (k : ℕ) := 20 * (2^k * 2)^3

def Missing : Prop :=
  ∀ {n k : ℕ} (A : Set (Bits (Fin (n+1)))), family A → closed A → Prefixes A k →
    {i : Fin n | ¬ witnessed A i.castSucc i.succ}.ncard ≤ exceptions k

end GroupOptimization.GeneralDeltaIP.PrefixTest
