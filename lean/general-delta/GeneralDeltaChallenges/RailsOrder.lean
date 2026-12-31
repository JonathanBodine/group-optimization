import GeneralDeltaChallenges.RecordsChoose

/-! # Comparisons of positions in an ordered sample -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rails

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

def earlier (v : Fin m → I → Rim n) (a b : I) :=
  ∀ i j, v i a < v j b

def together (v : Fin m → I → Rim n) (a b : I) :=
  ¬earlier v a b ∧ ¬earlier v b a

def rises (v : Fin m → I → Rim n) (a b : I) :=
  ∀ i j, i < j → v i a < v j b

structure Rules (v : Fin m → I → Rim n) : Prop where
  trans : ∀ {a b c}, rises v a b → rises v b c → rises v a c
  opposite : ∀ {a b c}, ¬rises v a b → ¬rises v b c → ¬rises v a c
  all : ∀ a b, earlier v a b ↔ rises v a b ∧ ¬rises v b a

def Compare : Prop :=
  ∀ {I : Type} {m n : ℕ} (v : Fin m → I → Rim n), 3 ≤ m → Orderly v → Rules v

def before (b : Bool) (x y : Rim n) := if b then x < y else y < x

def forward (v : Fin m → I → Rim n) (a : I) : Bool := decide (rises v a a)

def Cohorts : Prop :=
  ∀ {I : Type} {m n : ℕ} (v : Fin m → I → Rim n), 3 ≤ m → Orderly v →
    Equivalence (together v) ∧ ∀ a b, together v a b → forward v a = forward v b ∧
      ∀ i j, i < j → before (forward v a) (v i a) (v j b)

def Sides : Prop :=
  ∀ {I : Type} {m n : ℕ} (v : Fin m → I → Rim n), Orderly v →
    ∀ a b, together v a b → ∀ i j, side (v i a) = side (v j b)

def Endpoints : Prop :=
  ∀ {m n : ℕ} (g : Fin m → Fin 3 → Gap n), 2 ≤ m → Orderly (ends g) →
    ∀ a x y, together (ends g) (a,x) (a,y)

end GroupOptimization.GeneralDeltaIP.Rails
