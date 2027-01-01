import GeneralDeltaChallenges.Paper6TablePotential
import GeneralDeltaChallenges.Paper6Closure
import GeneralDeltaChallenges.FlowSeries

/-! # Lemma 6.4(3), signed-end flows

A native bounded variable is the two-ended table with keys
`(x,-x,0)` and linear cost and gain. The third site is unplaced.
In `Instance` the balance vector is the one attained by the given
unlabelled optimum. Its auxiliary price quote is arbitrary and unused.
The step occurrences with nonzero key are counted exactly once in the
list of lifted simple cycles. We impose no packing or gap hypothesis. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns GroupConstrainedIP
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}

def native (lo hi c : ℤ) (g : G) : Family ℤ G :=
  ⟨Icc lo hi,fun x ↦ ![x,-x,0],fun x ↦ x • g,fun x ↦ c*x⟩

def NativeExchange : Prop := ∀ {G : Type} [AddCommGroup G] (lo hi c : ℤ) (g : G),
  Realization (native lo hi c g)

structure Placed (J : Flow.Tables.Instance G) : Prop where
  exchange : ∀ i, (J.T i).Exchange
  separate : ∀ j k l v a b, J.A j k = some (v,a) → J.A j l = some (v,b) → k = l
  missing : ∀ j k, J.A j k = none → ∀ z, J.move j z k = 0

def Directed (J : Flow.Tables.Instance G) := ∀ j k v b, J.A j k = some (v,b) → b = true

def used {I : Type} (D : J.Series I) (S : Finset I) := S.filter fun i ↦ D.step i ≠ 0

def RealSteps {I : Type} (D : J.Series I) (S : Finset I)
    (f : ↥(used D S) → Dart (Fin J.n)) :=
  ∀ i : ↥(used D S), ∃ a b, a ≠ b ∧ D.step i = rootKey a b ∧
    J.A (D.slot i) a = some (f i).tail ∧ J.A (D.slot i) b = some (f i).head

def FewCycles [Fintype G] {I : Type} (D : J.Series I) (S : Finset I) :=
  ∃ (f : ↥(used D S) → Dart (Fin J.n))
    (L : List (SimpleCycle (gainLift f (fun i ↦ D.gain i)))),
    RealSteps D S f ∧ L.length < Fintype.card G ∧
    ∀ w : ↥(used D S) → ℤ, ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum =
      ∑ i ∈ (used D S).attach, w i

def FlowProximity : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (J : Flow.Tables.Instance G), Placed J →
    (∀ y, total J.A J.T y = total J.A J.T J.x → cost J.T J.x ≤ cost J.T y) →
    (∃ y, J.feasible y) →
    ∃ (z : J.Word) (I : Type) (D : J.Series I) (S : Finset I),
      J.optimal z ∧ D.Tight S z ∧ FewCycles D S ∧
      (S.filter fun i ↦ D.step i = 0).card < Fintype.card G ∧
      (∀ i k, |J.move i (z i) k| ≤ 2 * ((Fintype.card G : ℤ) - 1)) ∧
      (Directed J → ∀ i k, |J.move i (z i) k| ≤ (Fintype.card G : ℤ) - 1)

def ExchangeLemma : Prop :=
  TURealization ∧ ScalarStructure ∧ Closure ∧ PotentialProximity ∧ NativeExchange ∧ FlowProximity

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
