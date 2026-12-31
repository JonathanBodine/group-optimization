import GeneralDeltaChallenges.LaminarColors

/-! # Ordered obstructions to approximation by laminar rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def triple (a : Bool) : Bits (Fin 3) := if a then ![0,1,1] else ![1,0,1]

def forbidden (f : J → Bits I) (n : ℕ) :=
  ∃ (u : Fin n → Bool → J) (v : Fin n → Fin 3 → I)
    (T B : Bool → Bits (Fin 3)),
    Injective (uncurry u) ∧ Injective (uncurry v) ∧
    (∀ i a b, f (u i a) (v i b) = T a b + triple a b) ∧
    (∀ i j, i < j → ∀ a b, f (u i a) (v j b) = T a b) ∧
    (∀ i j, i < j → ∀ a b, f (u j a) (v i b) = B a b)

def avoids (f : J → Bits I) (H : ℕ → ℕ) (k : ℕ) :=
  ∀ r ≤ k, ∀ g, edit f g Set.univ r → ¬forbidden g (H r)

def Exclusion : Prop :=
  ∀ H : ℕ → ℕ, (∀ r, 2 ≤ H r) → ∃ k : ℕ, 1 ≤ k ∧
    ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (f : J → Bits I),
      avoids f H k → Interpolation.laminarCost f Set.univ k

structure Sample (f : J → Bits I) (m n : ℕ) where
  row : Fin m → J
  col : Fin n → I
  part : Fin n → Fin n → Prop
  bad : ∀ u : Fin m → Bits (Fin n), (∀ a b c, part b c → u a b = u a c) →
    ∃ a b, ∀ x y : ZMod 2, ∃ l, f (row a) (col l) - u a l = x ∧ f (row b) (col l) - u b l = y

def later (p q : Sample f m n) :=
  (∀ a b, p.row a ≠ q.row b) ∧ (∀ a b, p.col a ≠ q.col b) ∧
    ∀ a b c, q.part b c → f (p.row a) (q.col b) = f (p.row a) (q.col c)

def ThinSamples : Prop :=
  ∀ m n k : ℕ, 2 ≤ k → ∃ t : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J]
    (f : J → Bits I) (p : Fin t → Sample f m n),
    (∀ i j, i < j → later (p i) (p j)) → forbidden f k

end GroupOptimization.GeneralDeltaIP.Laminar
