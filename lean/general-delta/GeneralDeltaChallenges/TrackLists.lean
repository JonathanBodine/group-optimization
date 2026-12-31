import GeneralDeltaChallenges.TrackScore

/-! # A bounded number of ordered row lists -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def curves (A : Chart R C S T) (p : R → K) (f : R → ℕ) :=
  ∀ k, Set.InjOn f (cell p k) ∧ monotoneOn A f (cell p k)

def SplitScores : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T I : Type} [Fintype S] [Fintype T] [Fintype I] [Fintype C],
    Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T) (p : I → R),
    valid A → Injective p → (∀ i j, A.out (p i) = A.out (p j)) →
    let x := fun d i ↦ ((score A d (p i)).val : ℤ)
    ∀ a b, ∃ c : I → Fin (4^k), ∀ j, aligned (x a) (x b) (cell c j)

def RowClasses : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
    Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
    ∃ c : R → Fin k, ∀ j, (∀ i ∈ cell c j, ∀ l ∈ cell c j, A.out i = A.out l) ∧
      oriented (fun d i ↦ ((score A d i).val : ℤ)) (cell c j)

def Tracks : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
    Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
    ∃ c : R → Fin k, ∃ f, curves A c f

end GroupOptimization.GeneralDeltaIP.Track
