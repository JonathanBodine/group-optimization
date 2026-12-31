import GeneralDeltaChallenges.FlowRoots
import GeneralDeltaChallenges.FlowTrail

/-! # Splitting an optimum into conformal steps and then into lifted cycles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

def portion {α I : Type} [AddCommMonoid α] {s : ℕ} (slot : I → Fin s) (f : I → α)
    (S : Finset I) (i : Fin s) := ∑ l ∈ S, if slot l = i then f l else 0

structure Series (J : Instance G) (I : Type) where
  slot : I → Fin J.s
  step : I → Triple
  gain : I → G
  pay : I → ℤ

namespace Series

variable {I : Type} (D : J.Series I)

def delta (l : I) := emit (J.A (D.slot l)) (D.step l)

def Reaches (S : Finset I) (z : J.Word) :=
  (∀ i, J.move i (z i) = portion D.slot D.step S i) ∧
  (∀ i, J.shift i (z i) = portion D.slot D.gain S i) ∧
  cost J.T z - cost J.T J.x ≤ ∑ l ∈ S, D.pay l

def Offered := ∀ S, ∃ z, D.Reaches S z

def Conformal (y : J.Word) :=
  ∀ l, D.step l ∈ UnitTransferOrZero ∧
    Polyhedra.ConformalTo (D.step l) (J.move (D.slot l) (y (D.slot l)))

structure Tight (S : Finset I) (z : J.Word) : Prop where
  offered : D.Offered
  directions : ∃ y, D.Conformal y
  looks : D.Reaches S z
  exactCost : cost J.T z - cost J.T J.x = ∑ l ∈ S, D.pay l
  minimal : Trail.Thin D.delta D.gain S
  best : J.optimal z

end Series

def ThinSeries : Prop :=
  ∀ {G : Type} [AddCommGroup G] {J : Instance G} {r : ℕ}, J.Ready r →
    ∀ y, J.optimal y → ∃ (I : Type) (D : J.Series I) (S : Finset I) (z : J.Word), D.Tight S z

def Roots.usage (R : J.Roots E) (i : Fin J.s) (k : Fin 3) (e : E × Bool) :=
  if R.table e.1 = i then |rootKey (R.plus e.1) (R.minus e.1) k| else 0

def Roots.fee (R : J.Roots E) (e : E × Bool) :=
  R.w e.1 - 2 * J.q.loss (R.table e.1)

def still (J : Instance G) (z : J.Word) :=
  univ.filter fun i ↦ z i ≠ J.x i ∧ J.move i (z i) = 0

structure Trace [Fintype G] (R : J.Roots E) (z : J.Word)
    (L : List (SimpleCycle R.graph)) : Prop where
  best : J.optimal z
  few : L.length < Fintype.card G
  quiet : (J.still z).card < Fintype.card G
  counts : ∀ i k, |J.move i (z i) k| =
    ((L.flatMap fun C ↦ C.arcs).map (R.usage i k)).sum
  bill : ((L.flatMap fun C ↦ C.arcs).map R.fee).sum ≤ J.excess z

def OptimalTrace : Prop :=
  ∀ {G E : Type} [AddCommGroup G] [Fintype G] {J : Instance G} {r : ℕ} (R : J.Roots E),
    R.Full → J.Ready r → ∀ y, J.optimal y →
      ∃ (z : J.Word) (L : List (SimpleCycle R.graph)), Trace R z L

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
