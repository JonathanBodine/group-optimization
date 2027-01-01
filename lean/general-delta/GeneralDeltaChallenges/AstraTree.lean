import GeneralDeltaChallenges.AstraShore
import GeneralDeltaChallenges.AstraNarrow
import Challenges.GroupConstrainedIP.TreeMarkers

/-! # Theorem 1.3. Labelled optimization along a tree and the light-shore criterion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Finset

/-- The auxiliary parent convention is solely for naming the two
components of each edge. It need not attain the minimum in the theorem. -/
structure Tree (n : ℕ) where
  m : ℕ
  e : ℕ
  T : Assembly.Rooted m e
  home : Fin n → Fin m

namespace Tree

variable {n : ℕ} (A : Tree n)

abbrev Vertex := Fin A.m
abbrev Edge := Fin A.e

def incident (v : A.Vertex) :=
  univ.filter fun i ↦ A.T.parent i = v ∨ A.T.child i = v

def leaf (v : A.Vertex) := (A.incident v).card ≤ 1

def part (v : A.Vertex) := univ.filter fun j ↦ A.home j = v

def other (v : A.Vertex) (i : A.Edge) :=
  if A.T.parent i = v then A.T.child i else A.T.parent i

/-- The set of vertices of the component of i avoiding o. -/
def away (o : A.Vertex) (i : A.Edge) : Finset A.Vertex :=
  if o ∈ A.T.branch i then (A.T.branch i)ᶜ else A.T.branch i

def onNodes (X : Finset A.Vertex) : Mask n := univ.filter fun j ↦ A.home j ∈ X
def side (o : A.Vertex) (i : A.Edge) := A.onNodes (A.away o i)

def promise (L : Space n) (D k : ℕ) : Prop :=
  (∀ v, (A.incident v).card ≤ 3) ∧
  (∀ j, A.leaf (A.home j)) ∧
  ∀ v, A.leaf v → Cap.AtMost (sectionSpace L (A.part v : Set (Fin n))) D ∧
    cutOrder L (A.part v) ≤ k

def cost (L : Space n) (a : Vec ℚ n) (W : ℕ) (o : A.Vertex) :=
  max 1 (univ.sup fun i ↦ omega L a (A.side o i) W)

def budget (L : Space n) (a : Vec ℚ n) (W : ℕ) :=
  univ.inf' ⟨A.T.root, mem_univ _⟩ (A.cost L a W)

/-- Finite, redundant incidence encoding of the unrooted tree.
One slot per leaf part (and an empty part), and at each vertex
one slot per possible excluded incident edge, plus the full join.
An index for a nonincident edge repeats the full join. -/
abbrev Task := Option A.Vertex ⊕ (A.Vertex × Option A.Edge)

def number := Fintype.equivFin A.Task

def nodes (v : A.Vertex) (p : Option A.Edge) :=
  match p with
  | none => univ
  | some e => if e ∈ A.incident v then (A.away v e)ᶜ else univ

def mask : A.Task → Mask n
  | .inl none => ∅
  | .inl (some v) => A.part v
  | .inr (v,p) => A.onNodes (A.nodes v p)

def inputs (v : A.Vertex) (p : Option A.Edge) : Finset (Option A.Edge) :=
  (univ.filter fun i ↦ i ∈ A.incident v ∧ some i ≠ p).image some ∪
    if A.leaf v then {none} else ∅

def child (v : A.Vertex) : Option A.Edge → A.Task
  | none => .inl (some v)
  | some e => .inr (A.other v e,some e)

def port (j : ℕ) : A.Task → A.Task
  | .inl _ => .inl none
  | .inr (v,p) =>
    let I := A.inputs v p
    if h : j < I.card then A.child v (I.equivFin.symm ⟨j,h⟩) else .inl none

abbrev slots := Fintype.card A.Task
def tips := univ.filter fun i ↦ (A.number.symm i).isLeft
def region (i : Fin A.slots) := A.mask (A.number.symm i)
def dep (j : ℕ) (i : Fin A.slots) := A.number (A.port j (A.number.symm i))

/-- Computed solely from the tree and the leaf assignment.
All sets, flags and indices are independent of L, W, B and the prices. -/
def code := Value.pair (.mask A.tips) (.vec A.slots fun i ↦
  .pair (.mask (A.region i)) (.pair (.bit (decide (A.region i = univ)))
    (.pair (.idx (A.dep 0 i).val) (.pair (.idx (A.dep 1 i).val) (.idx (A.dep 2 i).val)))))

end Tree

/-- The finite case uses the actual width as an index in the encoding
of the endpoints. With an infinite endpoint, the index is the supplied
circuit bound. Neither format contains a budget or optimal root. -/
inductive Range (I : RawBox)
  | finite (l u : Vec ℤ I.n) (ll : I.lower = fun j ↦ some (l j))
      (uu : I.upper = fun j ↦ some (u j))
  | infinite (C : ℕ) (pos : 1 ≤ C) (bound : I.CircuitBound C)

namespace Range

variable {I : RawBox}

def width (g : ℕ) : Range I → ℕ
  | .finite l u _ _ => univ.sup fun j ↦ (u j - l j).toNat
  | .infinite C _ _ => 2*(I.n+g)*C

def data : Range I → Value
  | .finite l u _ _ => .pair (.bit false) (.idx (univ.sup fun j ↦ (u j - l j).toNat))
  | .infinite C _ _ => .pair (.bit true) (.idx C)

end Range

def source (I : RawBox) (T : Tree I.n) (F : Range I) :=
  Value.pair I.input (.pair T.code F.data)

def onTrees : Prop :=
  ∀ D g k : ℕ, 1 ≤ D → 1 ≤ g → ∃ (q : ICode) (d e : ℕ), ∀ (I : RawBox) (T : Tree I.n)
    (F : Range I), I.L.m ≤ g → T.promise I.space D k →
    let W := F.width g
    let B := T.budget I.space I.a.val W
    Solves q d e (I.n + I.m + T.m + W + B) (source I T F) I.Correct

def criterion : Prop :=
  ∀ {n} (T : Tree n) (L : Space n) (a : Vec ℚ n) (k W c : ℕ),
    (∀ i, cutOrder L (T.side T.T.root i) ≤ k) →
    (∀ i, Light L (T.side T.T.root i) c ∨ Light L (T.side T.T.root i)ᶜ c) →
    T.budget L a W ≤ (1+n*c*W)^k

def AlongTree : Prop := onTrees ∧ criterion

end GroupOptimization.GeneralDeltaIP.Astra.Shore
