import GeneralDeltaChallenges.Main
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! # Uniqueness of a tropical Plücker array from rectangle values -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

def Slots (p m : ℕ) (S : Finset ℕ) := S ⊆ range (p+m) ∧ S.card = p

def rect (p r a : ℕ) := range (p-r) ∪ Ico (p-r+a) (p+a)

def addPair (X : Finset ℕ) (a b : ℕ) := insert a (insert b X)

structure Quad (p m : ℕ) (X : Finset ℕ) (a b c d : ℕ) : Prop where
  inside : X ⊆ range (p+m)
  count : X.card + 2 = p
  ab : a < b
  bc : b < c
  cd : c < d
  stop : d < p + m
  na : a ∉ X
  nb : b ∉ X
  nc : c ∉ X
  nd : d ∉ X

def Plucker (p m : ℕ) (V : Finset ℕ → ℤ) :=
  ∀ ⦃X a b c d⦄, Quad p m X a b c d →
    V (addPair X a c) + V (addPair X b d) =
      min (V (addPair X a b) + V (addPair X c d)) (V (addPair X a d) + V (addPair X b c))

def ArrayUnique : Prop :=
  ∀ {p m : ℕ} {V W : Finset ℕ → ℤ}, Plucker p m V → Plucker p m W →
    (∀ r ≤ p, ∀ a ≤ m, V (rect p r a) = W (rect p r a)) →
    ∀ S, Slots p m S → V S = W S

end GroupOptimization.GeneralDeltaIP.FlowScalar
