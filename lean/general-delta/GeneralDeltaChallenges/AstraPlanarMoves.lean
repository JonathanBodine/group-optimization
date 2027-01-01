import GeneralDeltaChallenges.Paper6Displacement
import GeneralDeltaChallenges.AstraCharges

/-! # Signed moves with repeated table placements (12.4) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

/-- Two signed ends. The first sign is recorded directly and the second
is negated. Equal base vertices and loops in the lift are permitted. -/
structure Pair (V : Type) where
  tail : State V
  head : State V

def cover {V : Type} {H : Type} (f : I → Pair V) (g : I → H) :
    GainMultidigraph (State V) (I × Bool) H where
  tail e := if e.2 then (f e.1).tail else mate (f e.1).head
  head e := if e.2 then (f e.1).head else mate (f e.1).tail
  gain e := g e.1

def Endpoints (D : J.Series I) (S : Finset I)
    (f : ↥(used D S) → Pair (Fin J.n)) :=
  ∀ i : ↥(used D S), ∃ a b, a ≠ b ∧ D.step i = rootKey a b ∧
    J.A (D.slot i) a = some (f i).tail ∧ J.A (D.slot i) b = some (f i).head

/-- Testing against all weights expresses that each nonzero occurrence
appears exactly once. There is a single combined move count, including
all steps of zero trace. -/
def Decomposed [Fintype G] (D : J.Series I) (S : Finset I) :=
  ∃ (f : ↥(used D S) → Pair (Fin J.n))
    (L : List (SimpleCycle (cover f (fun i ↦ D.gain i)))),
    Endpoints D S f ∧
    L.length + (S.filter fun i ↦ D.step i = 0).card < Fintype.card G ∧
    ∀ w : ↥(used D S) → ℤ, ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum =
      ∑ i ∈ (used D S).attach, w i

/-- The rational charge on occurrence l is D.pay l divided by a.
Every sublist is available with the indicated trace and label at
each table, within its own cost bound. The full list is tight. -/
def StepLists (D : J.Series I) (S : Finset I) (z : J.Word) : Prop :=
  ∃ a : ℤ, 0 < a ∧
    (∀ U : Finset I, U ⊆ S → ∃ w : J.Word,
      (∀ i, J.move i (w i) = portion D.slot D.step U i) ∧
      (∀ i, J.shift i (w i) = portion D.slot D.gain U i) ∧
      ∀ i, a * ((J.T i).c (w i) - (J.T i).c (J.x i)) ≤ portion D.slot D.pay U i) ∧
    ∀ i, a * ((J.T i).c (z i) - (J.T i).c (J.x i)) = portion D.slot D.pay S i

/-- The steps add up to the trace and label changes at every table.
Their decomposition counts cycles and zero steps together. -/
def Close [Fintype G] (J : Flow.Tables.Instance G) (z : J.Word) :=
  (∃ (I : Type) (D : J.Series I) (S : Finset I),
    (∃ y, D.Conformal y) ∧
    (∀ i, J.move i (z i) = portion D.slot D.step S i) ∧
    (∀ i, J.shift i (z i) = portion D.slot D.gain S i) ∧
    StepLists D S z ∧ Decomposed D S) ∧
  (∀ i k, |J.move i (z i) k| ≤ 2 * ((Fintype.card G : ℤ) - 1)) ∧
  (Directed J → ∀ i k, |J.move i (z i) k| ≤ (Fintype.card G : ℤ) - 1)

/-- A native interval has traces (x,-x,0) and its third coordinate
unplaced. The two vertices can be ordered so an ordinary pair uses
positive placements. The fixed balance is the balance of J.x. -/
def SignedProximity : Prop := NativeExchange ∧
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (J : Flow.Tables.Instance G),
    (∀ i, Balance.Exchange (J.T i)) →
    (∀ j k, J.A j k = none → ∀ z, J.move j z k = 0) →
    (∀ y, total J.A J.T y = total J.A J.T J.x → cost J.T J.x ≤ cost J.T y) →
    (∃ y, J.feasible y) → ∃ z, J.optimal z ∧ Close J z

end GroupOptimization.GeneralDeltaIP.Astra.Planar
