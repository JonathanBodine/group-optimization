import GeneralDeltaChallenges.JumpPath

/-! # Sampling the visits of a parallel family -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def loc (L : Plan A K n) (z : Fin k → I → R) (i : I) :=
  fun u ↦ L.pos (z u i)

structure Visits (L : Plan A K n) (p : Fin (m+2) → K)
    (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R) (b : Bool) : Prop where
  atRole : ∀ u i, L.place (z u i) = p i
  ordered : ∀ i, Injective (loc L z i)
  apart : crosses b (loc L z 0) (loc L z (Fin.last (m+1)))
  test : ∀ (i : Fin (m+2)) (j : Fin (m+1)), i = j.castSucc ∨ i = j.succ →
    ∀ u v, u ≠ v →
      (L.pos (z u i) < L.gap (p i) (x v j) ↔ L.pos (z u i) < L.pos (z v i))

def SampleRows : Prop :=
  ∀ {R C S T K : Type} {n k m : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool),
    tight L → Family L p x b → ∃ z, Visits L p x z b

def DistinctRows : Prop :=
  ∀ {R C S T K : Type} {n k m : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R) (b : Bool),
    simple p → Visits L p x z b → clean z

def Overlap : Prop :=
  ∀ {K : Type} {m : ℕ} (p : Fin (m+2) → K), simple p →
    ∀ i j, p i = p j → i = j ∨ (i = 0 ∧ j = Fin.last (m+1)) ∨ (i = Fin.last (m+1) ∧ j = 0)

end GroupOptimization.GeneralDeltaIP.Jump
