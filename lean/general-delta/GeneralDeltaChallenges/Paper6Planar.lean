import GeneralDeltaChallenges.Paper6Tables
import GeneralDeltaChallenges.FlowScalar

/-! # Lemma 6.5, simultaneous planar realizations of the scalar table

The planar graph convention is Whitney's abstract dual characterization.
We require a connected finite dual on exactly the same edge set satisfying
Euler's equality, with integral circulations precisely its tensions in
both directions. Bridges are permitted, with corresponding dual loops.

The output is one shared array of costs and bounds, split-grid endpoints
and dimensions. The corner graph is decoded directly from the row-major
arc indices. Three extra fixed arcs at a star or at the corner terminals
implement the two boundary translations. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


structure Graph (E V : Type) where
  t : E → V
  h : E → V

namespace Graph

variable {E V W : Type} (D : Graph E V)

def gradient (a : V → ℤ) (i : E) := a (D.h i) - a (D.t i)

def connected := ∀ a, D.gradient a = 0 → ∀ u v, a u = a v

def loopless := ∀ i, D.t i ≠ D.h i

variable [Fintype E] [Fintype V] [DecidableEq V]

def balance := net D.t D.h

def dual [Fintype W] [DecidableEq W] (F : Graph E W) :=
  D.connected ∧ F.connected ∧ Fintype.card V + Fintype.card W = Fintype.card E + 2 ∧
    (∀ x, D.balance x = 0 ↔ ∃ a, F.gradient a = x) ∧
    (∀ x, F.balance x = 0 ↔ ∃ a, D.gradient a = x)

def planar := ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (F : Graph E W), D.dual F

def small (_D : Graph E V) (R : ℕ) :=
  Fintype.card V ≤ 18*R^2 + 6*R + 4 ∧ Fintype.card E ≤ 27*R^2 + 6*R + 3

end Graph

structure Data where
  p : ℕ
  m : ℕ
  d : Fin 3 → ℕ
  tail : Fin (p*(m*3)) → Fin (3+p*(m*2))
  head : Fin (p*(m*3)) → Fin (3+p*(m*2))
  c : Fin (p*(m*3)) → ℤ
  base : Triple
  K : ℤ

namespace Data

variable (D : Data)

abbrev n := D.p * (D.m*2)
abbrev a := D.p * (D.m*3)
abbrev Edge := Fin D.a ⊕ Fin 3
abbrev Site := Option (Fin (3+D.n))
abbrev Face := Option (Fin D.p × Fin D.m)
abbrev Corner := D.Face ⊕ Fin 3

def body : Gadget := ⟨D.n,D.a,D.tail,D.head,D.c,D.base,D.K⟩

def encode : Value := .pair (.idx D.p) (.pair (.idx D.m)
  (.pair (.vec 3 fun i ↦ .idx (D.d i)) D.body.input))

def port (i : Fin 3) : D.Site := some (i.castAdd D.n)

def flow : Graph D.Edge D.Site :=
  ⟨Sum.elim (some ∘ D.tail) (fun _ ↦ none),Sum.elim (some ∘ D.head) D.port⟩

def cell (r a : ℕ) : D.Face :=
  if h : r < D.p ∧ a < D.m then some (⟨r,h.1⟩,⟨a,h.2⟩) else none

def rim (k : ℕ) := D.cell (D.p-k) (k-D.p)

def cut (i : Fin 3) := ![0,D.d 0,D.d 0+D.d 1] i

def anchor (i : Fin 3) := D.rim (D.cut i)

def index : Arc D.p D.m ≃ Fin D.a :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def start (i : Fin D.a) : D.Face :=
  let e := D.index.symm i
  some (e.1,e.2.1)

def stop (i : Fin D.a) : D.Face :=
  let e := D.index.symm i
  let r := e.1.val
  let a := e.2.1.val
  ![D.cell (r+1) a,D.cell r (a+1),D.cell (r+1) (a+1)] e.2.2

def tension : Graph D.Edge D.Corner :=
  ⟨Sum.elim (Sum.inl ∘ D.start) (Sum.inl ∘ D.anchor),
   Sum.elim (Sum.inl ∘ D.stop) Sum.inr⟩

def shift (i : Fin 3) : ℤ := ![0,D.base 0,D.base 0+D.base 1] i

def lower (f : Triple) : D.Edge → ℤ := Sum.elim (fun _ ↦ 0) f
def upper (f : Triple) : D.Edge → ℤ := Sum.elim (fun _ ↦ 1) f

def width (f : Triple) := ∀ i, 0 ≤ D.upper f i - D.lower f i ∧ D.upper f i - D.lower f i ≤ 1

def allowed (f : Triple) (x : D.Edge → ℤ) := D.lower f ≤ x ∧ x ≤ D.upper f

def cost (x : D.Edge → ℤ) : ℤ := ∑ i, Sum.elim D.c (fun _ ↦ 0) i * x i

def inflow (q : Triple) (x : D.Edge → ℤ) : Prop :=
  D.allowed D.base x ∧ ∀ v, D.flow.balance x v = ∑ i, q i * unit (D.port i) v

def potential (q : Triple) (x : D.Edge → ℤ) : Prop :=
  D.allowed D.shift x ∧ ∃ y, D.tension.gradient y = x ∧
    ∀ i, y (.inr (i+1)) - y (.inr i) = q i

def realizes (l u : Triple) (C : Triple → ℤ) (F : Triple → (D.Edge → ℤ) → Prop) :=
  (∀ q x, F q x → Tables.Box l u q ∧ C q - D.K ≤ D.cost x) ∧
  ∀ q, Tables.Box l u q → ∃ x, F q x ∧ D.cost x = C q - D.K

structure Correct (R : ℕ) (l u : Triple) (C : Triple → ℤ) : Prop where
  flow_planar : D.flow.planar
  flow_connected : D.flow.connected
  flow_loopless : D.flow.loopless
  flow_size : D.flow.small R
  flow_width : D.width D.base
  flow_cost : D.realizes l u C D.inflow
  tension_planar : D.tension.planar
  tension_connected : D.tension.connected
  tension_loopless : D.tension.loopless
  tension_size : D.tension.small R
  tension_width : D.width D.shift
  tension_cost : D.realizes l u C D.potential

end Data

abbrev Table := Menu PUnit

def input (T : Table) := Value.pair (.pair (.idx 1) (.rat 1))
  (T.input (Equiv.ofUnique (Fin 1) PUnit))

structure Given {G : Type} [AddCommGroup G] (T : Menu G) (R : ℕ) (l u : Triple) (C : Triple → ℤ) : Prop where
  nonempty : 0 < T.size
  costs : Tables.Costs T l u C
  roots : Tables.RootInequalities l u C
  width : ∀ i, u i - l i ≤ 2 * R

def Realizations : Prop :=
  ∃ (q : ICode) (a b : ℕ), ∀ (T : Table) R l u C, Given T R l u C →
    Runs q a b T.size (input T) fun out ↦ ∃ D : Data, out = D.encode ∧ D.Correct R l u C

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
