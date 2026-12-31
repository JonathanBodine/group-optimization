import GeneralDeltaChallenges.ExchangeCoordinates
import GeneralDeltaChallenges.ExchangeTransfer

/-! # Step coordinates and the remaining incidence equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ}

abbrev Survive (V : Type) (D : E → ℕ) (f : E) := Nodes V (shorten D f)
abbrev Kept (D : E → ℕ) (f : E) := Others (direct D f)

def first (a : E → V) (D : E → ℕ) (f : E) :=
  rest (direct D f) (source a (shorten D f))

def last (z : E → V) (D : E → ℕ) (f : E) :=
  rest (direct D f) (target z (shorten D f))

def along (F K : Type) [Field K] (D : E → ℕ) (f : E) :=
  read K (Sum.inr (α := F) ∘ onPath D f)

def outside (F K : Type) [Field K] (D : E → ℕ) (f : E) :=
  read K (Sum.inr (α := F) ∘ other D f)

variable [Fintype E]

def rhs (F K : Type) [Field K] (a z : E → V) (D : E → ℕ) (f : E) :
    (F ⊕ Steps D → K) →ₗ[K] (Survive V D f → K) :=
  - (read K Sum.inr).comp ((flux F K (first a D f) (last z D f)).comp
    (read K (Sum.map id (other D f))))

def original (F K : Type) [Field K] (a z : E → V) (D : E → ℕ) :=
  flux F K (source a D) (target z D)

def RhsDot : Prop :=
  ∀ {E V F K : Type} [Field K] [Fintype E] [Fintype V] [Fintype F]
    (a z : E → V) (D : E → ℕ) (f : E) (w : F ⊕ Steps D → K) (u : Survive V D f → K),
    rhs F K a z D f w ⬝ᵥ u =
      - (outside F K D f w ⬝ᵥ diff K (first a D f) (last z D f) u)

def RhsAt : Prop :=
  ∀ {E V F K : Type} [Field K] [Fintype E] [Fintype V] [Fintype F]
    (a z : E → V) (D : E → ℕ) (f : E) (w : F ⊕ Steps D → K) (v : Survive V D f),
    (along F K D f w = 0 ∨ (v ≠ .inl (a f) ∧ v ≠ .inl (z f))) →
    rhs F K a z D f w v = - original F K a z D w (.inr (nodes V D f v))

def InternalAt : Prop :=
  ∀ {E V F K : Type} [Field K] [Fintype E] [Fintype V] [Fintype F]
    (a z : E → V) (D : E → ℕ) (f : E) (w : F ⊕ Steps D → K) (i : Fin (D f)),
    original F K a z D w (.inr (internal V D f i)) =
      along F K D f w i.castSucc - along F K D f w i.succ

end GroupOptimization.GeneralDeltaIP.PathExchange
