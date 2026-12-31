import GeneralDeltaChallenges.TrackCells
import GeneralDeltaChallenges.BorderDiagonal

/-! # Counting the support of a row on a column class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def columnClass (A : Chart R C S T) (d : Bits T) := {j | A.feed j = d}

def score [Fintype C] (A : Chart R C S T) (d : Bits T) (i : R) :
    Fin (Fintype.card C+1) :=
  ⟨(supportAt A d i).ncard,Nat.lt_succ_of_le (by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _)⟩

def HeightOrder : Prop :=
  ∀ {R C S T : Type} [Fintype C] (A : Chart R C S T) (d : Bits T) (i j : R),
    valid A → A.out i = A.out j →
    (score A d i ≤ score A d j ↔ supportAt A d i ⊆ supportAt A d j)

def ScoreAxis : Prop :=
  ∀ {I R C S T : Type} [Fintype C] (A : Chart R C S T) (d : Bits T) (p : I → R),
    valid A → (∀ i j, A.out (p i) = A.out (p j)) →
    Axis A p (columnClass A d) (score A d ∘ p) 0

def monotoneOn (A : Chart R C S T) (f : R → ℕ) (D : Set R) :=
  ∀ j, ∃ u : ZMod 2, ∀ i ∈ D, ∀ l ∈ D, f i ≤ f l → A.entry i j ≠ u → A.entry l j ≠ u

def Line : Prop :=
  ∀ {R C S T : Type} [Fintype C] (A : Chart R C S T) (D : Set R) (f : R → ℕ),
    valid A → Injective f → (∀ i ∈ D, ∀ j ∈ D, A.out i = A.out j) →
    (∀ d, aligned f (fun i ↦ ((score A d i).val : ℤ)) D) → monotoneOn A f D

end GroupOptimization.GeneralDeltaIP.Track
