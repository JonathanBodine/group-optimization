module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Minimal
public import Mathlib.Order.SupClosed
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntegerData

/-!
# Ring families, minimizers and positive sets (Sections 1–3)

A function on a family is written as a function on finite sets. Only its values
on members of the family enter the inequalities, the answers and the oracle.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization
namespace Positive

variable {V : Type*} [DecidableEq V]

/-- Section 1. A ring family is a sublattice under inclusion. Join is union and meet
is intersection. Binary closure allows the empty family. -/
def RingFamily (L : Finset (Finset V)) : Prop :=
  IsSublattice (↑L : Set (Finset V))

end Positive

namespace GroupSFM

variable {V G C : Type*} [DecidableEq V]

/-- Theorem 1.1. The submodular inequality for f on members of L. -/
def SubmodularOn [Add C] [LE C] (L : Finset (Finset V)) (f : Finset V → C) : Prop :=
  ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

/-- Equation (1.2). Members of L with label sum r. -/
def fiber [AddCommGroup G] [DecidableEq G] (L : Finset (Finset V)) (g : V → G) (r : G) :
    Finset (Finset V) :=
  L.filter fun X ↦ (∑ v ∈ X, g v) = r

/-- Theorem 1.1. S belongs to the indicated family and minimizes f on it. -/
def Minimizes [Preorder C] (L : Finset (Finset V)) (f : Finset V → C) (S : Finset V) : Prop :=
  S ∈ L ∧ IsMinOn f ↑L S

/-- Theorem 1.1 and Section 2.1. A minimizer and its value, or none for an empty family. -/
abbrev Reply (V C : Type*) := Option (Finset V × C)

/-- Theorem 1.1. The empty case encodes +∞. Otherwise the reported value must be exact. -/
def Answer [Preorder C] (L : Finset (Finset V)) (f : Finset V → C) : Reply V C → Prop
  | none => L = ∅
  | some (S, z) => Minimizes L f S ∧ z = f S

end GroupSFM

namespace CongruencySubmodular

open GroupSFM.Machine

variable {n : ℕ}

/-- Theorem 1.1. Required and excluded sets and the arcs of the implication digraph.
Requiring and excluding the same vertex describes the empty family (Appendix D). -/
structure Description (n : ℕ) where
  required : Finset (Fin n)
  excluded : Finset (Fin n)
  arcs : List (Fin n × Fin n)
  nodup : arcs.Nodup

/-- Theorem 1.1. Only sets satisfying all three membership conditions belong to L. -/
def Description.family (D : Description n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun X ↦
    D.required ⊆ X ∧ Disjoint X D.excluded ∧ ∀ a ∈ D.arcs, a.1 ∈ X → a.2 ∈ X

/-- Theorem 1.1. Two masks and the list of arcs describe L without listing its members. -/
def Description.input (D : Description n) : Value :=
  .pair (.pair (.mask D.required) (.mask D.excluded)) (.ofList .endpoints D.arcs)

/-- Theorem 1.1. The value oracle accepts precisely the incidence vectors of members. -/
def Description.oracle (D : Description n) (f : Finset (Fin n) → ℚ) : Oracle :=
  ⟨n, fun X ↦ X ∈ D.family, f⟩

end CongruencySubmodular

namespace Positive

variable {V : Type*} [DecidableEq V]

/-- Theorem 1.2 and Proposition A.1. A reward F is supermodular when −F is submodular
on the family. The rewards are real in Theorem 1.2 and integer in Proposition A.1. -/
def Supermodular {C : Type*} [Add C] [Neg C] [LE C]
    (L : Finset (Finset V)) (F : Finset V → C) : Prop :=
  GroupSFM.SubmodularOn L (-F)

/-- Theorems 1.2 and 6.1. P meets every positive member of L. For tables,
positivity is tested before subtracting penalties. -/
def Meets (L : Finset (Finset V)) (F : Finset V → ℝ) (P : Finset V) : Prop :=
  ∀ X ∈ L, 0 < F X → (X ∩ P).Nonempty

/-- Theorem 1.2 and Proposition 4.1. For every ring family on V containing ∅, if the
normalized supermodular reward is nonpositive on members of label zero, some set of
at most h elements meets every positive member. -/
def TransversalBound (V G : Type*) [DecidableEq V] [AddCommGroup G] (h : ℕ) : Prop :=
  ∀ (L : Finset (Finset V)) (F : Finset V → ℝ) (g : V → G),
    RingFamily L → ∅ ∈ L → Supermodular L F → F ∅ = 0 →
    (∀ X ∈ L, (∑ v ∈ X, g v) = 0 → F X ≤ 0) →
    ∃ P : Finset V, P.card ≤ h ∧ Meets L F P

end Positive

namespace GroupSFM

variable {V C : Type*} [DecidableEq V]

/-- Corollaries 1.3 and 5.1. A minimizing member, or infeasibility if L is empty. -/
def Selection [Preorder C] (L : Finset (Finset V)) (f : Finset V → C) : Option (Finset V) → Prop
  | none => L = ∅
  | some X => Minimizes L f X

/-- Section 2. The subfamily L[P,Q] requires P and excludes Q. -/
def pin (L : Finset (Finset V)) (P Q : Finset V) : Finset (Finset V) :=
  L.filter fun X ↦ P ⊆ X ∧ Disjoint X Q

/-- Lemma 2.2, Theorem 6.2 and Proposition C.3. An ordinary minimization call
requires at most h elements and excludes at most h + 1. Any minimizer of f on
L[P,Q] and its value may be returned, or an empty reply if L[P,Q] is empty.
`Machine.minimizationCall` reads the two masks of P and Q. Its reply is an empty
vector or a singleton vector containing a mask and a rational register. -/
def oracleCall {n : ℕ} (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ) (h : ℕ) :
    Machine.Value → Machine.Cost → Machine.Value → Prop :=
  Machine.minimizationCall fun P Q reply ↦
    P.card ≤ h ∧ Q.card ≤ h + 1 ∧ Answer (pin L P Q) f reply

/-- Section 2. The least minimizer is contained in every minimizer. -/
def Least [Preorder C] (L : Finset (Finset V)) (f : Finset V → C) (S : Finset V) : Prop :=
  IsLeast {X | Minimizes L f X} S

/-- Section 2.1. Enum(h) lists S if it is the least minimizer of f for some disjoint
sets P and Q of at most h required and h excluded elements, respectively. -/
def Listed [Preorder C] (h : ℕ) (L : Finset (Finset V)) (f : Finset V → C) (S : Finset V) : Prop :=
  ∃ P Q, Disjoint P Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧ Least (pin L P Q) f S

end GroupSFM

namespace CongruencySubmodular.Transversals

open GroupSFM
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Section 3. A minimal positive set is inclusion-minimal among members with F > 0. -/
def MinimalPositive (L : Finset (Finset V)) (F : Finset V → ℝ) (X : Finset V) : Prop :=
  Minimal (fun Y ↦ Y ∈ L ∧ 0 < F Y) X

/-- Section 3 and Appendix C. The family 𝓡 of minimal positive sets avoiding J. -/
def survivors (L : Finset (Finset V)) (F : Finset V → ℝ) (J : Finset V) :=
  let L_J := pin L ∅ J
  L_J.filter (MinimalPositive L_J F)

/-- Lemma 3.2 and Appendix C. T_J is the union of the surviving minimal positive sets. -/
def T (L : Finset (Finset V)) (F : Finset V → ℝ) (J : Finset V) :=
  (survivors L F J).biUnion id

end CongruencySubmodular.Transversals

namespace Positive

/-- Proposition 4.1. All bounds valid for every instance of Theorem 1.2 over G. -/
def transversalBounds (G : Type) [AddCommGroup G] : Set ℕ :=
  {h | ∀ (V : Type) [Fintype V] [DecidableEq V], TransversalBound V G h}

end Positive

namespace CongruencySubmodular

open GroupSFM

/-- Section 1 and Proposition 4.1. On the full power set of h vertices, only ∅ has
label zero. For F(X) = |X| the whole ground set is the unique transversal. For
f(X) = −|X|, Enum(k) misses the unique optimum at target zero whenever k < h. -/
def CardinalityExample {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G]
    [DecidableEq G] (labels : V → G) (h : ℕ) : Prop :=
  let L : Finset (Finset V) := Finset.univ
  let F := fun X : Finset V ↦ (X.card : ℝ)
  let f := fun X : Finset V ↦ -(X.card : ℚ)
  Fintype.card V = h ∧ fiber L labels 0 = {∅} ∧
    Positive.Supermodular L F ∧ F ∅ = 0 ∧
    (∀ P, Positive.Meets L F P ↔ P = Finset.univ) ∧
    SubmodularOn L f ∧ (∀ X, Minimizes (fiber L labels 0) f X ↔ X = ∅) ∧
    ∀ k < h, ¬ Listed k L f ∅

/-- Section 2.1, Propositions A.1 and A.2. Enum(5) misses all optima for one residue
modulo six. The residue is feasible, but each listed candidate in that class is beaten
in the same class. The objective is −F in A.1 and the undirected cut capacity in A.2. -/
def EnumerationFailsModSix {V : Type} [DecidableEq V] (L : Finset (Finset V))
    (f : Finset V → ℤ) (r : ℕ) : Prop :=
  (∃ X ∈ L, X.card % 6 = r) ∧
  ∀ X, Listed 5 L f X → X.card % 6 = r → ∃ Y ∈ L, Y.card % 6 = r ∧ f Y < f X

end CongruencySubmodular
end GroupOptimization
