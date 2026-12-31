import GeneralDeltaChallenges.JumpUniform

/-! # Recovering switch positions from a jump -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def zone [LinearOrder P] (a b : P) := Set.Ioc (min a b) (max a b)

structure Window (k r : ℕ) where
  prev : Fin r → Fin k
  mid : Fin r → Fin k
  post : Fin r → Fin k
  low : ∀ i, prev i < mid i
  high : ∀ i, mid i < post i
  sep : ∀ i j, i < j → post i < prev j

def Thirds : Prop :=
  ∀ k r : ℕ, 3*r ≤ k → Nonempty (Window k r)

def Recover : Prop :=
  ∀ {R C S T K I J : Type} {n k : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (B : Band I J S T) (z : Fin k → I → R) (x : Fin k → J → C) (p : I → K),
    recurring A B z x → (∀ u i, L.place (z u i) = p i) →
    ∀ i j, arc B i j → ∀ u v w, u < v → v < w →
      contacts L (p i) (x v j) ∧ L.gap (p i) (x v j) ∈ zone (loc L z i u) (loc L z i w)

def Separated : Prop :=
  ∀ {P : Type} [LinearOrder P] {k r : ℕ} (f : Fin k → P) (W : Window k r)
    (x y : Fin r → P), (StrictMono f ∨ StrictAnti f) →
    (∀ i, x i ∈ zone (f (W.prev i)) (f (W.post i))) →
    (∀ i, y i ∈ zone (f (W.prev i)) (f (W.post i))) →
    Injective x ∧ spaced x y

def StillCross : Prop :=
  ∀ {P : Type} [LinearOrder P] {k r : ℕ} (f g : Fin k → P) (W : Window k r)
    (x y : Fin r → P) (b : Bool), crosses b f g →
    (∀ i, x i ∈ zone (f (W.prev i)) (f (W.post i))) →
    (∀ i, y i ∈ zone (g (W.prev i)) (g (W.post i))) →
    crosses b x y

end GroupOptimization.GeneralDeltaIP.Jump
