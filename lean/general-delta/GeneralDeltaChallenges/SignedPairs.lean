import GeneralDeltaChallenges.PieceBound
import GeneralDeltaChallenges.Mirror

/-! # Signed pairs and their directed two-sheeted lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

abbrev State (V : Type) := V × Bool

def mate {V : Type} (x : State V) : State V := (x.1,!x.2)

def sgn (b : Bool) : ℤ := if b then 1 else -1

structure Dart (V : Type) where
  tail : State V
  head : State V
  diff : tail.1 ≠ head.1

variable {V I : Type}

def atom (x : State V) (v : V) : ℤ := if v = x.1 then sgn x.2 else 0

def Dart.val (e : Dart V) : V → ℤ := atom e.tail - atom e.head

def Dart.Goes (e : Dart V) (x y : State V) : Prop :=
  (x = e.tail ∧ y = e.head) ∨ (x = mate e.head ∧ y = mate e.tail)

def lift (L : Set (Dart V)) : Gain.Mirror (State V) where
  rev := mate
  inv := by rintro ⟨v,b⟩; simp [mate]
  adj x y := ∃ e, e ∈ L ∧ (e.Goes x y ∨ e.Goes y x)
  symm := by rintro u v ⟨e,h,g⟩; exact ⟨e,h,g.symm⟩
  flip := by
    rintro u v ⟨e,h,g⟩
    have aux {x y} (a : e.Goes x y) : e.Goes (mate y) (mate x) := by
      rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl (by simp [mate])
    exact ⟨e,h,g.elim (fun a ↦ Or.inr (aux a)) (fun a ↦ Or.inl (aux a))⟩
  free := by rintro ⟨u,b⟩ _ _; cases b <;> simp [mate]

def Values (f : I → Dart V) (i : I) : V → ℤ := (f i).val

def Ordered (f : I → Dart V) (X : Finset V) : Prop :=
  ∃ τ : State V → ℕ, Function.Injective τ ∧
    ∀ i x y, (f i).Goes x y → x.1 ∉ X → y.1 ∉ X → τ x < τ y

def Degree [Fintype I] (f : I → Dart V) (d : ℕ) : Prop :=
  ∀ v, ∑ i, |Values f i v| ≤ (d : ℤ)

def Signs (η : V → ℤ) : Prop := ∀ v, |η v| = 1

def PhysicalFeedback : Prop :=
  ∀ p d c : ℕ, 0 < d → ∃ k : ℕ, ∀ {I V : Type} [Fintype I] [Fintype V] (f : I → Dart V),
    (lift (Set.range f)).Pack univ p → Degree f d → Limited (Values f) c →
      ∃ X : Finset V, X.card ≤ k ∧ Ordered f X

def OrderedBalance : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (f : I → Dart V) (d : ℕ), Degree f d →
    ∀ X : Finset V, Ordered f X → ∃ η : V → ℤ, Signs η ∧
      ∑ i, |η ⬝ᵥ Values f i| ≤ mass (∑ i, Values f i) + 4 * (d : ℤ) * X.card

def BalancedDeletion : Prop :=
  ∀ p d c b : ℕ, 0 < d → ∃ K : ℕ, ∀ {I V : Type} [Fintype I] [Fintype V] (f : I → Dart V),
    (lift (Set.range f)).Pack univ p → Degree f d → Limited (Values f) c →
    mass (∑ i, Values f i) ≤ b →
      ∃ η : V → ℤ, Signs η ∧ ∑ i, |η ⬝ᵥ Values f i| ≤ (K : ℤ)

def FeedbackReduction : Prop := PhysicalFeedback → BalancedDeletion

end GroupOptimization.GeneralDeltaIP.Flow
