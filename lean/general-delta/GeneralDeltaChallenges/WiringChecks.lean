import GeneralDeltaChallenges.WiringKit

/-! # Testing equalities on a bounded set of sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wiring

open Finset Function
open scoped Classical

open Relations Anchors Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def reflThrough (p q : I → Fin n) : Test n := fun a b ↦ ∀ i, a (p i) = b (q i)

def Matching : Prop :=
  ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
    ∀ {I : Type} [Fintype I] (p q : I → Fin n), Fintype.card I ≤ k →
      Injective p → Injective q → U.allows (reflThrough p q)

def readsOnly (S : Set (Fin n)) (q : Test n) :=
  ∀ a b c, (∀ i ∈ S, a i = b i) → (q a c ↔ q b c)

def LocalCheck : Prop :=
  ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
    ∀ (S : Set (Fin n)) (q : Test n), S.ncard ≤ k → readsOnly S q → U.allows q →
    ∀ i ∈ S, ∀ j ∈ S, U.allows (fun a b ↦ a i = a j ∧ q a b)

def LocalChecks : Prop :=
  ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
    ∀ (S : Set (Fin n)) (q : Test n), S.ncard ≤ k → readsOnly S q → U.allows q →
    ∀ D : Set (Fin n × Fin n), D ⊆ S ×ˢ S →
      U.allows (fun a b ↦ (∀ t ∈ D, a t.1 = a t.2) ∧ q a b)

end GroupOptimization.GeneralDeltaIP.Wiring
