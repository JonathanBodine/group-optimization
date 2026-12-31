import GeneralDeltaChallenges.TrackNetSpans

/-! # Separating the internal visits of a family of routes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def cohort (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) :=
  Pairwise (fun u v ↦ Disjoint (D u) (D v)) ∧ ∀ u, owned L U a i (D u) p (x u)

def prevGap (L : Plan A K n) (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C)
    (j : Fin m) (u : Fin k) := L.gap (p j.succ.castSucc) (x u j.castSucc)

def nextGap (L : Plan A K n) (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C)
    (j : Fin m) (u : Fin k) := L.gap (p j.succ.castSucc) (x u j.succ)

def smallOn (L : Plan A K n) (U : Set K) (b : ℕ) :=
  ∀ a ∈ U, ∀ i, capacity (net L U) (early (point a) i) (late (point a) i) b

def Parallel : Prop :=
  ∀ {R C S T K : Type} {n m k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
    (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
    cohort L U a i D p x → (∀ j, spaced (prevGap L p x j) (nextGap L p x j)) →
    0 < k → simple p ∧ Family L p x true ∧ ∀ u, Injective (x u)

def Crowded : Prop :=
  ∀ {R C S T K : Type} {n m k b : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
    (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
    cohort L U a i D p x → smallOn L U b → ∀ j v,
    (∀ u, min (prevGap L p x j u) (nextGap L p x j u) ≤ v ∧
      v ≤ max (prevGap L p x j u) (nextGap L p x j u)) → k ≤ b+1

def SameRoute : Prop :=
  ∀ (f : ℕ → ℕ) (m b : ℕ), ∃ r : ℕ,
    ∀ {R C S T K : Type} {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
      (a : K) (i : ℕ) (D : Fin k → Set (Node K C n))
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C),
      limited L f → smallOn L U b → cohort L U a i D p x → k ≤ r

end GroupOptimization.GeneralDeltaIP.TrackNet
