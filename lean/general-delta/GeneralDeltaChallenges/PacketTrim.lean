import GeneralDeltaChallenges.PacketBracket

/-! # Propagating strict separation after trimming the extremes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def live (r : Fin k) (d : ℕ) := d ≤ r.val ∧ r.val + d < k

def sorted (x : Fin t → Fin k → ℤ) (d : ℕ) :=
  (∀ u i j, live i d → live j d → i < j → x u i < x u j) ∧
    ∀ u v, u < v → ∀ i j, live i d → live j d → x u i < x v j

def spaced [LinearOrder P] (x y : Fin k → P) :=
  ∀ i j, i ≠ j →
    max (x i) (y i) < min (x j) (y j) ∨ max (x j) (y j) < min (x i) (y i)

def Scaled : Prop :=
  ∀ {P : Type} [LinearOrder P] {k : ℕ} (f : P → ℤ) (x y : Fin k → P),
    directs f → spaced x y → spaced (f ∘ x) (f ∘ y)

def delivered (x y : Fin t → Fin k → ℤ) (d : ℕ) :=
  (∀ u i j, live i d → live j d → i < j →
      max (x u i) (y u i) < min (x u j) (y u j)) ∧
    ∀ u v, u < v → ∀ i j, live i (d+1) → live j (d+1) →
      max (x u i) (y u i) < min (x v j) (y v j)

def Trim : Prop :=
  ∀ {t k : ℕ} (x y : Fin t → Fin k → ℤ) (d : ℕ), (∀ u, spaced (x u) (y u)) →
    (∀ u i j, live i d → live j d → i < j → x u i ≤ x u j) →
    (∀ u v, u < v → ∀ i j, live i d → live j d → x u i ≤ x v j) →
    delivered x y d

def Depart : Prop :=
  ∀ {t k : ℕ} (x y : Fin t → Fin k → ℤ) (d : ℕ), delivered x y d → sorted y (d+1)

end GroupOptimization.GeneralDeltaIP.Packet
