import GeneralDeltaChallenges.Paper6Views
import GeneralDeltaChallenges.Paper6Planar
import GroupOptimization.Minimization.Lists

/-! # Theorem 6.7, simultaneous lists for signed potentials with three-terminal tables

The disjoint sum is given in blocks. Each block has the prescribed
packing bound, so the blocks can be the connected components. A
signed-pair system is in dense form with a common redundant cap k,
encoded in a single register. The strong bound is independent of k.

An entry is indexed as a row of its table. Several rows can have
the same geometric key. Their row numbers distinguish the possible
key-and-label selections without supplying any gains to the algorithm.
The theorem only needs the scalar box and root hypotheses on prices.
The number of label terms, their arities up to d, the group and the
target may all be chosen after the computation. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box FlowPrivate ResiduePatterns
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

structure Rows where
  m : ℕ
  q : Fin m → Triple
  c : Fin m → ℤ
  valid : ∀ i, q i ∈ W

namespace Rows

variable (T : Rows)

def menu : Menu (Fin (T.m+1)) :=
  ⟨T.m,T.q,Fin.castSucc,T.c,T.valid,fun _ _ h ↦ Fin.castSucc_injective _ (congrArg Prod.snd h)⟩

def input := T.menu.input (Equiv.refl _)

def Scalar := 0 < T.m → ∃ l u C, Tables.Costs T.menu l u C ∧ Tables.RootInequalities l u C

end Rows

structure Component where
  n : ℕ
  s : ℕ
  C : Stable.Box.System (Fin n)
  w : Fin n → ℤ
  T : Fin s → Rows
  p : Fin s → Fin 3 → Site n

namespace Component

variable (J : Component)

def size := J.n + J.s + ∑ i, (J.T i).m

def data := Value.pair (raw J.C) (.pair (.integerVector J.w)
  (.pair (.vec J.s fun i ↦ (J.T i).input) (.vec J.s fun i ↦ .vec 3 fun a ↦ site (J.p i a))))

def touch (i : Fin J.s) (v : Literal (Fin J.n)) := ∃ a, J.p i a = some v

/-- Two placed sites require equal orientation in signed coordinates. -/
def palette : Clause.System (Fin J.n) where
  allowed := fun _ ↦ True
  ban := fun x y ↦ edge J.C x y ∨ (x.1 ≠ y.1 ∧ ∃ j a b, J.touch j (x.1,a) ∧ J.touch j (y.1,b) ∧
    (x.2 == a) ≠ (y.2 == b))
  symm := by
    rintro x y (e|⟨ne,j,a,b,h,k,m⟩)
    · exact .inl ((signs J.C).symm e)
    exact .inr ⟨ne.symm,j,b,a,k,h,m.symm⟩
  diff := by rintro x y (h|h) <;> exact h.1

structure Valid (r : ℕ) : Prop where
  scalar : ∀ i, (J.T i).Scalar
  consistent : ∀ j v a b, J.touch j (v,a) → J.touch j (v,b) → a = b
  packed : Clause.Packing J.palette r

abbrev Stamp := ∀ i, Fin (J.T i).m
abbrev Point := (Fin J.n → ℤ) × J.Stamp

def code (x : J.Point) := Value.pair (.integerVector x.1) (.vec J.s fun i ↦ .idx (x.2 i).val)

def key (i : Fin J.s) (x : Fin J.n → ℤ) : Triple :=
  fun a ↦ value x (J.p i (a+1)) - value x (J.p i a)

def feasible (x : J.Point) := holds J.C x.1 ∧ ∀ i, (J.T i).q (x.2 i) = J.key i x.1

def gain (x : J.Point) := J.w ⬝ᵥ x.1 - ∑ i, (J.T i).c (x.2 i)

end Component

structure Cluster where
  q : ℕ
  part : Fin q → Component

namespace Cluster

variable (P : Cluster)

def size := P.q + ∑ i, (P.part i).size

def input := Value.pair (.pair (.idx 1) (.rat 1)) (.vec P.q fun i ↦ (P.part i).data)

abbrev Point := ∀ i, (P.part i).Point
abbrev Variable := ∀ i, Fin (P.part i).n → ℤ
abbrev Index := Σ i, Fin (P.part i).s

def code (x : P.Point) := Value.vec P.q fun i ↦ (P.part i).code (x i)

def feasible (x : P.Point) := ∀ i, (P.part i).feasible (x i)

def gain (x : P.Point) := ∑ i, (P.part i).gain (x i)

def selection (x : P.Point) (j : P.Index) := (x j.1).2 j.2

def Labels (d : ℕ) {H : Type} [AddCommGroup H] (f : P.Point → H) :=
  ∃ (a : P.Variable →+ H) (b : ℕ) (t : Fin b → P.Point → H),
    (∀ i, ∃ S : Finset P.Index, S.card ≤ d ∧ ∀ x y,
      (∀ j ∈ S, P.selection x j = P.selection y j) → t i x = t i y) ∧
    ∀ x, f x = a (fun i ↦ (x i).1) + ∑ i, t i x

def Hits (g d : ℕ) (X : List P.Point) : Prop :=
  (∀ x ∈ X, P.feasible x) ∧
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (f : P.Point → H),
    Fintype.card H ≤ g → P.Labels d f →
    ∀ x, P.feasible x → ∃ y ∈ X, f y = f x ∧ P.gain x ≤ P.gain y

end Cluster

def Simultaneous : Prop :=
  ∀ r g d : ℕ, ∃ (q : ICode) (u e : ℕ), ∀ P : Cluster, (∀ i, (P.part i).Valid r) →
    Runs q u e P.size P.input fun v ↦ ∃ X, v = .list P.code X ∧ P.Hits g d X

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
