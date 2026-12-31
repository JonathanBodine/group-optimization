import GeneralDeltaChallenges.TrackConflict

/-! # Threshold columns on a finite order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

/-- Between any two distinct positions there is a column switching between
them. Each row has its own initial bit on this order. -/
def Axis [LinearOrder P] (A : Chart R C S T) (p : I → R) (D : Set C)
    (x : I → P) (u : I → ZMod 2) :=
  ∀ i j, x i < x j → ∃ c ∈ D, (∀ r, x r ≤ x i → A.entry (p r) c = u r) ∧
    (∀ r, x j ≤ x r → A.entry (p r) c ≠ u r)

def Forward [LinearOrder P] (x : I → P) (v : Fin n → Bool → I) :=
  ∀ i j, i < j → ∀ a b, x (v i a) < x (v j b)

def reversal [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q)
    (v : Fin n → Bool → I) :=
  Forward x v ∧ Forward y v ∧ ∀ i, x (v i false) < x (v i true) ∧ y (v i true) < y (v i false)

def ReverseAxis : Prop :=
  ∀ {I P R C S T : Type} [LinearOrder P] (A : Chart R C S T) (p : I → R)
    (D : Set C) (x : I → P) (u : I → ZMod 2),
    Axis A p D x u → Axis A p D (OrderDual.toDual ∘ x) (fun i ↦ u i + 1)

def Orient : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q]
    (x : I → P) (y : I → Q) (D : Finset (conflict x y)), k ≤ D.card →
    (D : Set (conflict x y)).Pairwise (fun i j ↦ Disjoint (region x y i) (region x y j)) →
    ∃ v : Fin n → Bool → I, reversal x y v ∨ reversal x (OrderDual.toDual ∘ y) v

end GroupOptimization.GeneralDeltaIP.Track
