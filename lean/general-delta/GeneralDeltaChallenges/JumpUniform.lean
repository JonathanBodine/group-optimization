import GeneralDeltaChallenges.JumpVisits

/-! # Uniform samples of a parallel family -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def progress (L : Plan A K n) (z : Fin k → I → R) :=
  ∀ i, StrictMono (loc L z i) ∨ StrictAnti (loc L z i)

def Crossing : Prop :=
  ∀ {R C S T K : Type} {n k m : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R)
    (b : Bool) (B : Band (Fin (m+2)) (Fin (m+1)) S T), 3 ≤ k →
    Visits L p x z b → progress L z → recurring A B z x → chain (arc B) id id

def UniformVisits : Prop :=
  ∀ h m t : ℕ, 3 ≤ t → ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
    {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K)
    (x : Fin k → Fin (m+1) → C) (b : Bool),
    valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → simple p →
    Family L p x b → (∀ u, Injective (x u)) → r ≤ k →
    ∃ (q : Fin t → Fin (m+1) → C) (z : Fin t → Fin (m+2) → R)
      (B : Band (Fin (m+2)) (Fin (m+1)) S T), Injective (uncurry z) ∧ Injective (uncurry q) ∧
      recurring A B z q ∧ Visits L p q z b ∧ progress L z ∧ chain (arc B) id id

end GroupOptimization.GeneralDeltaIP.Jump
