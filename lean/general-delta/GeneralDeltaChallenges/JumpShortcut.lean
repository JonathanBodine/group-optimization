import GeneralDeltaChallenges.JumpRecover
import GeneralDeltaChallenges.PacketStages

/-! # Taking every third copy along a shorter path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def SimpleSubpath : Prop :=
  ∀ {K : Type} {m l : ℕ} (p : Fin (m+2) → K) (u : Fin (l+2) → Fin (m+2)),
    simple p → Injective u → u 0 = 0 → u (Fin.last (l+1)) = Fin.last (m+1) → simple (p ∘ u)

def Restore : Prop :=
  ∀ {R C S T K : Type} {n k m l r : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R)
    (b : Bool) (B : Band (Fin (m+2)) (Fin (m+1)) S T), Injective (uncurry x) →
    recurring A B z x → Visits L p x z b → progress L z →
    ∀ (u : Fin (l+2) → Fin (m+2)) (v : Fin (l+1) → Fin (m+1)), chain (arc B) u v →
      u 0 = 0 → u (Fin.last (l+1)) = Fin.last (m+1) →
      ∀ W : Window k r, Family L (p ∘ u) (fun a ↦ x (W.mid a) ∘ v) b

def LongPath : Prop :=
  ∀ {R C S T K : Type} {n k m d t : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R)
    (b : Bool) (B : Band (Fin (m+2)) (Fin (m+1)) S T),
    Injective (uncurry z) → Injective (uncurry x) → recurring A B z x →
    Visits L p x z b → progress L z → chain (arc B) id id →
    simple p → restrained L d → 3 * count d ≤ k → t ≤ k → contains A d t

def BoundedFamily : Prop :=
  ∀ h d t m : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
    {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K)
    (x : Fin k → Fin (m+1) → C) (b : Bool),
    valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → simple p →
    Family L p x b → (∀ u, Injective (x u)) → restrained L d → ¬contains A d t → k ≤ r

end GroupOptimization.GeneralDeltaIP.Jump
