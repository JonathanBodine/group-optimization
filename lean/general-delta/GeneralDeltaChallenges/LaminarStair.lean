import GeneralDeltaChallenges.LaminarCollapse
import GeneralDeltaChallenges.InterpolationParity

/-! # Three independent readings of the kernel of an ordered block system -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def stair (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I) :=
  (∀ i a b, q i a (v i b) = triple a b) ∧ (∀ i j, i < j → ∀ a b, q i a (v j b) = 0)

def equations (q : Fin n → Bool → Bits I) := rows (uncurry q) Set.univ

def window [Fintype I] (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I) :=
  center (dual (equations q)) (Set.range (uncurry v))ᶜ

def StairThree : Prop :=
  ∀ {I : Type} [Fintype I] {n : ℕ} (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I),
    Injective (uncurry v) → stair q v → Three (window q v) Set.univ

def StairRank : Prop :=
  ∀ {I : Type} [Fintype I] {n : ℕ} (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I),
    Injective (uncurry v) → n ≤ finrank (ZMod 2) (window q v)

def EraseUpper : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (n : ℕ), forbidden f n →
    ∃ (R : Set J) (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I),
      Injective (uncurry v) ∧ stair q v ∧ distance (equations q) (rows f R) ≤ 2

def nearPins [Fintype I] (f : J → Bits I) (e : ℕ) :=
  ∀ R : Set J, closePairs (Interpolation.parity (rows f R)) e

def StairBound : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (e r n : ℕ),
    nearPins f e → edit f g Set.univ r → forbidden g n → n ≤ 3*(e+r+3)

def ReverseLaminar : Prop :=
  ∀ e : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (f : J → Bits I), nearPins f e → Interpolation.laminarCost f Set.univ k

end GroupOptimization.GeneralDeltaIP.Laminar
