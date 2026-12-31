import GeneralDeltaChallenges.TrackPlan

/-! # Refining each row list at a set of gaps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

structure Refines (L : Plan A K n) (M : Plan A J n) (g : J → K)
    (H : K → Set (Fin (n+1))) : Prop where
  part : ∀ i, g (M.place i) = L.place i
  row : ∀ i, M.pos i = L.pos i
  gap : ∀ a c, M.gap a c = L.gap (g a) c
  same : ∀ i j, L.place i = L.place j →
    (M.place i = M.place j ↔ ∀ t ∈ H (L.place i), L.pos i < t ↔ L.pos j < t)

def Refine : Prop :=
  ∀ {R C S T K : Type} [Fintype K] {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
    (H : K → Set (Fin (n+1))) (r : ℕ), (∀ a, (H a).ncard ≤ r) →
    ∃ (J : Type) (_ : Fintype J) (M : Plan A J n) (g : J → K),
      Fintype.card J ≤ Fintype.card K * 2^r ∧ Refines L M g H

def Retain : Prop :=
  ∀ {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
    (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
    (∀ a c, contacts M a c → contacts L (g a) c ∧ M.gap a c ∉ H (g a)) ∧
    (tight L → tight M) ∧ (compatible L → compatible M)

def OneSide : Prop :=
  ∀ {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
    (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
    ∀ a i j, contacts M a i → contacts M a j →
      sameSide (H (g a)) (M.gap a i) (M.gap a j)

def DistinctPieces : Prop :=
  ∀ {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
    (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
    ∀ a b, a ≠ b → g a = g b → (∃ i, M.place i = a) → (∃ i, M.place i = b) →
    ∃ t ∈ H (g a),
      ((∀ i, contacts M a i → M.gap a i < t) ∧ (∀ j, contacts M b j → t < M.gap b j)) ∨
      ((∀ i, contacts M a i → t < M.gap a i) ∧ (∀ j, contacts M b j → M.gap b j < t))

end GroupOptimization.GeneralDeltaIP.Track
