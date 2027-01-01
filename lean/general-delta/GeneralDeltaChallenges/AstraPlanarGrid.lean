import GeneralDeltaChallenges.FlowScalarNetwork

/-! # Paths, boundary slots and staircase flows (G.4, G.5 and G.7) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical

namespace Mesh

variable {p m : ℕ} {x : Arc p m → ℤ}

def Binary (x : Arc p m → ℤ) :=
  (∀ e, Bit (x e)) ∧ ∀ b r a, net tail head x (.inr (b,r,a)) = 0

/-- At a slot, the net inflow is minus the entry value or the exit
value. Slots are numbered from zero. -/
def selected (x : Arc p m → ℤ) := (range (p+m)).filter fun k ↦
  net tail head x (.inl k) + (if k < p then 1 else 0) = 1

def Goes (x : Arc p m → ℤ) (u v : Node) : List (Arc p m) → Prop
  | [] => u = v
  | e :: L => tail e = u ∧ x e = 1 ∧ Goes x (head e) v L

def visits (u : Node) (L : List (Arc p m)) := u :: L.map head

/-- Full directed paths, necessarily beginning and ending at slots. -/
def Path (x : Arc p m → ℤ) (i j : ℕ) (L : List (Arc p m)) :=
  i < p ∧ j < m ∧ Goes x (.inl i) (.inl (p+j)) L ∧ (visits (.inl i) L).Nodup

/-- Take the entire family of full paths. They cover precisely the
one-arcs, and any two different paths have disjoint vertex sets. -/
def Partition (x : Arc p m → ℤ) :=
  (∀ e, x e = 1 ↔ ∃ i j L, Path x i j L ∧ e ∈ L) ∧
  ∀ i j L i' j' L', Path x i j L → Path x i' j' L' →
    L ≠ L' → List.Disjoint (visits (.inl i) L) (visits (.inl i') L')

def FlowSets : Prop :=
  ∀ p m : ℕ, (∀ x : Arc p m → ℤ, Binary x →
    Slots p m (selected x) ∧ Partition x ∧ net tail head x = demand p (selected x)) ∧
    ∀ S, Slots p m S → ∃ x : Arc p m → ℤ, Binary x ∧ selected x = S

def Edge (p m : ℕ) (u v : Node) :=
  ∃ e : Arc p m, (tail e = u ∧ head e = v) ∨ (head e = u ∧ tail e = v)

def Joined (p m : ℕ) (S : Set Node) (i j : ℕ) :=
  Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ Edge p m u v) (.inl i) (.inl j)

def Nonalternation : Prop :=
  ∀ (p m i j k l : ℕ), i < j → j < p+m → k < l → l < p+m →
    ∀ S T, Disjoint S T → Joined p m S i j → Joined p m T k l →
      ¬ (i < k ∧ k < j ∧ j < l) ∧ ¬ (k < i ∧ i < l ∧ l < j)

/-- The L-shaped route indexed by s = 1,…,min(A,B). Row r counts
upwards from zero. Column a counts from the left, starting at zero.
Horizontal arcs are indexed by the cell they enter. -/
def bend (A B s : ℕ) (e : Arc p m) :=
  let r := e.1.val
  let a := e.2.1.val
  (e.2.2 ≠ 1 ∧ r+s = B ∧ a+s ≤ A) ∨ (e.2.2 ≠ 0 ∧ r+s ≤ B ∧ a+s = A)

def Forced : Prop :=
  ∀ (p m A B : ℕ), A ≤ m → B ≤ p →
    ∃ x : Arc p m → ℤ, Binary x ∧ selected x = rect p B A ∧
      (∀ y, Binary y → selected y = rect p B A → y = x) ∧
      ∀ e, x e = 1 ↔ ∃ s, 1 ≤ s ∧ s ≤ min A B ∧ bend A B s e

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
