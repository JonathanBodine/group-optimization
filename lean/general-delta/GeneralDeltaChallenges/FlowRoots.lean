import GeneralDeltaChallenges.FlowGap
import GeneralDeltaChallenges.FlowEquality

/-! # Labelled unit moves and their signed lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

open GainGraphs

def rootKey (a b : Fin 3) : Triple :=
  fun i ↦ (if i = a then 1 else 0) - if i = b then 1 else 0

namespace Instance

variable (J : Instance G)

structure Roots (E : Type) where
  table : E → Fin J.s
  item : ∀ u, Fin (J.T (table u)).size
  plus : E → Fin 3
  minus : E → Fin 3
  dart : E → Dart (Fin J.n)
  key : ∀ u, J.move (table u) (item u) = rootKey (plus u) (minus u)
  atPlus : ∀ u, J.A (table u) (plus u) = some (dart u).tail
  atMinus : ∀ u, J.A (table u) (minus u) = some (dart u).head

variable {J} {E : Type}

def Roots.w (R : J.Roots E) (u : E) := J.weight (R.table u) (R.item u)
def Roots.gain (R : J.Roots E) (u : E) := J.shift (R.table u) (R.item u)
def Roots.graph (R : J.Roots E) := gainLift R.dart R.gain

def Roots.Full (R : J.Roots E) :=
  ∀ i j a b, a ≠ b → J.move i j = rootKey a b →
    ∃ u, R.table u = i ∧ (R.item u).val = j.val ∧ R.plus u = a ∧ R.minus u = b

def rare (J : Instance G) (H : AddSubgroup G) (t : ℚ) :=
  univ.filter fun i ↦ ∃ j, J.move i j = 0 ∧ J.shift i j ∉ H ∧
    ((J.q.scale * ((J.T i).c j - (J.T i).c (J.x i)) : ℤ) : ℚ) ≤ t

end Instance

end GroupOptimization.GeneralDeltaIP.Flow.Tables
