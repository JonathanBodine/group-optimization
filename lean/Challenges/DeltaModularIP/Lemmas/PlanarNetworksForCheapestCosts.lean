module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.DeltaModularIP.Shared.RootInequalities

/-!
# Appendix G. Planar networks for the cheapest costs

Slots are numbered from zero, so `range p` is the paper's [p]. Coordinates 0, 1, 2 of a
trace stand for 1, 2, 3. We only evaluate an array on sets of the specified size.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Finset ResiduePatterns

namespace Planar

/-- Appendix G, hypotheses of Theorem 12.5. The cost f is finite exactly on Ω and
extended by +∞ off the zero-sum lattice. Both ends of each interval are attained
in the smallest box. -/
structure Table where
  ρ : ℕ
  positive : 1 ≤ ρ
  Ω : Finset Triple
  nonempty : Ω.Nonempty
  f : Triple → WithTop ℤ
  finite : ∀ ξ, f ξ ≠ ⊤ ↔ ξ ∈ Ω
  roots : RootInequalities Ω f
  l : Triple
  n : Fin 3 → ℕ
  box : ∀ ξ, ξ ∈ Ω ↔ ξ ∈ W ∧ ∀ k, l k ≤ ξ k ∧ ξ k ≤ l k + n k
  lower : ∀ k, ∃ ξ ∈ Ω, ξ k = l k
  upper : ∀ k, ∃ ξ ∈ Ω, ξ k = l k + n k
  width : ∀ k, n k ≤ 2 * ρ

namespace Table

variable (T : Table)

/-- Section G.1. The number of slots n̄ is the sum of the three run lengths. -/
def totalSlots : ℕ := T.n 0 + T.n 1 + T.n 2

/-- Section G.1. The number p of selected slots is minus the sum of the lower bounds.
Nonemptiness of Ω makes this difference nonnegative. -/
def p : ℕ := (-(T.l 0 + T.l 1 + T.l 2)).toNat

/-- Section G.1. The other m slots account for the columns of the grid. -/
def m : ℕ := T.totalSlots - T.p

/-- Section G.1. Run Oₖ consists of nₖ consecutive slots after all earlier runs. -/
def run (k : Fin 3) : Finset ℕ :=
  let start := ∑ i ∈ Iio k, T.n i
  Ico start (start + T.n k)

/-- Section G.1. The trace ξ(J) adds the number selected in each run to its lower bound. -/
def trace (J : Finset ℕ) : Triple := fun k ↦ T.l k + (J ∩ T.run k).card

/-- Section G.1. Subtract f₀ = f(ξ([p])) to obtain the integer array f̄. For p-sets
both traces are in Ω, so the default of `untopD` is never used. -/
def fbar (J : Finset ℕ) : ℤ :=
  (T.f (T.trace J)).untopD 0 - (T.f (T.trace (range T.p))).untopD 0

end Table

/-- Section G.1. A p-subset of the p + m slots. -/
def SlotSet (p m : ℕ) (J : Finset ℕ) : Prop := J ⊆ range (p + m) ∧ J.card = p

/-- Lemma G.1. Four ordered slots outside a set X of p − 2 slots.
The cardinality equation also requires p ≥ 2. -/
structure FourSlots (p m : ℕ) (X : Finset ℕ) (a b c d : ℕ) : Prop where
  inside : X ⊆ range (p + m)
  count : X.card + 2 = p
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < p + m
  outside : a ∉ X ∧ b ∉ X ∧ c ∉ X ∧ d ∉ X

/-- Section G.1. With X fixed, the subscript st means X ∪ {s,t}. -/
def pairValue {R : Type} (f : Finset ℕ → R) (X : Finset ℕ) (s t : ℕ) : R :=
  f (insert s (insert t X))

/-- Equation (G.2) for all choices of X and four slots, for integer or real arrays. -/
def FourPoint {R : Type} [LinearOrder R] [Add R] (p m : ℕ) (f : Finset ℕ → R) : Prop :=
  ∀ X a b c d, FourSlots p m X a b c d →
    let F := pairValue f X
    F a c + F b d = min (F a b + F c d) (F a d + F b c)

/-- Lemma G.2. The staircase set J(A,B) has p − B initial slots, then a gap of A
slots, followed by B more selected slots. -/
def staircase (p A B : ℕ) : Finset ℕ := range (p - B) ∪ Ico (p - B + A) (p + A)

variable {p m : ℕ}

/-! ### The grid Γ₀

For a cell (i,j) write r = p − i and a = j − 1. Thus r counts rows below the cell
and a counts columns to its left. This puts the entry and exit boundaries at a = 0
and r = 0 respectively. -/

/-- Section G.2. A slot wₛ has name `.inl s`. The input x and output z of a cell
have names `.inr (false,r,a)` and `.inr (true,r,a)`. Only names in the grid occur
as endpoints of arcs. -/
abbrev Vertex := ℕ ⊕ (Bool × ℕ × ℕ)

/-- Section G.2. Each cell indexes three arcs. Tag 0 enters from the west (entry or
east arc), tag 1 leaves to the south (south or exit arc), and tag 2 is internal. -/
abbrev Arc (p m : ℕ) := Fin p × Fin m × Fin 3

/-- Section G.2. The west predecessor is a slot or the preceding output in the row. -/
def west (p r a : ℕ) : Vertex :=
  if a = 0 then .inl (p - 1 - r) else .inr (true, r, a - 1)

/-- Section G.2. The south successor is a slot or the next input down the column. -/
def south (p r a : ℕ) : Vertex :=
  if r = 0 then .inl (p + a) else .inr (false, r - 1, a)

/-- Section G.2. Tails of the west-to-east, southbound and internal arcs. -/
def tail (e : Arc p m) : Vertex :=
  let r := e.1.val
  let a := e.2.1.val
  ![west p r a, .inr (true, r, a), .inr (false, r, a)] e.2.2

/-- Section G.2. Heads of the west-to-east, southbound and internal arcs. -/
def head (e : Arc p m) : Vertex :=
  let r := e.1.val
  let a := e.2.1.val
  ![.inr (false, r, a), south p r a, .inr (true, r, a)] e.2.2

/-- Section G.2. The entry of slot s reaches the leftmost input of row s + 1. -/
def entry (hm : 1 ≤ m) (s : Fin p) : Arc p m := (s.rev, ⟨0, hm⟩, 0)

/-- Section G.2. The exit to slot p + a leaves the bottom output of column a + 1. -/
def exit (hp : 1 ≤ p) (a : Fin m) : Arc p m := (⟨0, hp⟩, a, 1)

/-- Lemma G.3. Corner (i,j) has coordinates (p − i,j). For each arc the first
corner minus the second gives its value. The three pairs give Eᵢ,ⱼ₋₁, Sᵢⱼ and Iᵢⱼ. -/
def arcCorners (e : Arc p m) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let r := e.1.val
  let a := e.2.1.val
  ![((r, a), (r + 1, a)), ((r, a), (r, a + 1)), ((r, a), (r + 1, a + 1))] e.2.2

/-- Equation (G.3). The corner cₖ after k slots follows the west and then south sides. -/
def boundaryCorner (p k : ℕ) : ℕ × ℕ := (p - k, k - p)

/-- Section G.2. Net inflow at v is the incoming sum minus the outgoing sum. -/
def net {R : Type} [Ring R] (y : Arc p m → R) (v : Vertex) : R :=
  ∑ e, ((if head e = v then 1 else 0) - (if tail e = v then 1 else 0)) * y e

/-- Section G.2. Circulations conserve at every input and output. Slots are exempt. -/
def Circulation {R : Type} [Ring R] (y : Arc p m → R) : Prop :=
  ∀ b r a, net y (.inr (b, r, a)) = 0

/-- Lemma G.3. Y vanishes on the top row and right column. Extending by zero beyond
these sides represents each function on the corners exactly once. -/
def Normalized (p m : ℕ) (Y : ℕ × ℕ → ℝ) : Prop :=
  ∀ r a, p ≤ r ∨ m ≤ a → Y (r, a) = 0

/-- Lemma G.3. Take the indicated difference of Y at the two corners of each arc. -/
def differences (Y : ℕ × ℕ → ℝ) (e : Arc p m) : ℝ :=
  Y (arcCorners e).1 - Y (arcCorners e).2

/-- Lemma G.3. Every value of a real function is an integer. -/
def IntegralValues {I : Type} (f : I → ℝ) : Prop := ∀ i, ∃ z : ℤ, f i = z

/-- Section G.2. A flow is an integral circulation with values in {0,1}. -/
def Flow (y : Arc p m → ℤ) : Prop :=
  (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧ Circulation y

/-- Lemma G.4. At an entry the net inflow is minus the entry value, and at an
exit it is the exit value. Thus J(y) selects unused entries and used exits. -/
def selected (y : Arc p m → ℤ) : Finset ℕ :=
  (range (p + m)).filter fun s ↦ net y (.inl s) + (if s < p then 1 else 0) = 1

/-- Lemmas G.4 and G.5. A path in the underlying undirected grid has distinct
vertices. Each arc joins successive vertices in either order. -/
structure GridPath (p m : ℕ) where
  length : ℕ
  vertex : Fin (length + 1) ↪ Vertex
  arc : Fin length → Arc p m
  follows : ∀ i, s(tail (arc i), head (arc i)) = s(vertex i.castSucc, vertex i.succ)

/-- Lemma G.5. Q joins the slot vertices wₛ and wₜ, listed in that order. -/
def GridPath.Joins (Q : GridPath p m) (s t : ℕ) : Prop :=
  Q.vertex 0 = .inl s ∧ Q.vertex (Fin.last Q.length) = .inl t

/-- Lemma G.4. The arcs of value one are exactly a family of vertex-disjoint directed
paths from used entries to used exits. The family may be empty. -/
def PathDecomposition (y : Arc p m → ℤ) : Prop :=
  ∃ (t : ℕ) (Q : Fin t → GridPath p m),
    (Pairwise fun i j ↦ Disjoint (Set.range (Q i).vertex) (Set.range (Q j).vertex)) ∧
    (∀ i, ∃ s < p, ∃ a < m, (Q i).Joins s (p + a)) ∧
    (∀ i k, tail ((Q i).arc k) = (Q i).vertex k.castSucc ∧
      head ((Q i).arc k) = (Q i).vertex k.succ) ∧
    ∀ e, y e = 1 ↔ ∃ i, e ∈ Set.range (Q i).arc

/-- Lemma G.6. The least cost f̄′ of a flow selecting J. For a p-set, Lemma G.4
makes the finite set of costs nonempty. -/
def leastFlowCost (γ : Arc p m → ℝ) (J : Finset ℕ) : ℝ :=
  sInf {c | ∃ y, Flow y ∧ selected y = J ∧ c = ∑ e, γ e * (y e : ℝ)}

/-- Lemma G.7. Qₛ enters row p − B + s, runs east to column A − s + 1 and goes
south to its exit. The first clause takes west and internal arcs along the row,
the second takes internal and south arcs down the column, including the bend. -/
def OnStaircasePath (A B s : ℕ) (e : Arc p m) : Prop :=
  let r := e.1.val
  let a := e.2.1.val
  (r + s = B ∧ a + s ≤ A ∧ e.2.2 ≠ 1) ∨ (r + s ≤ B ∧ a + s = A ∧ e.2.2 ≠ 0)

/-- Section G.3. The price ϖ(i,j) for the path bending in cell (i,j), here
written in the paper's one-based row and column coordinates. -/
def Table.varpi (T : Table) (i j : ℕ) : ℤ :=
  T.fbar (staircase T.p j (T.p - i + 1)) - T.fbar (staircase T.p (j - 1) (T.p - i))

/-- Lemma G.8. Charge ϖ(i,1) at entry and successive differences on east arcs.
All internal, south and exit arcs have cost zero. -/
def Table.cost (T : Table) (e : Arc T.p T.m) : ℤ :=
  let i := T.p - e.1.val
  let a := e.2.1.val
  if e.2.2 = 0 then
    if a = 0 then T.varpi i 1 else T.varpi i (a + 1) - T.varpi i a
  else 0

end Planar

open Planar
open SignedCycles renaming Transfer → UnitTransfer

/-- Equation (G.1) (Root inequalities). Specialize the standing hypothesis of
Appendix G to two equal unit transfers or two with inner product one, when
all four values are finite. -/
theorem planarRootInequality (T : Table) (ξ ϑ₁ ϑ₂ : Triple)
    (h₁ : UnitTransfer ϑ₁) (h₂ : UnitTransfer ϑ₂) (h : ϑ₁ = ϑ₂ ∨ ϑ₁ ⬝ᵥ ϑ₂ = 1)
    (hξ : ξ ∈ T.Ω) (hξ₁ : ξ + ϑ₁ ∈ T.Ω) (hξ₂ : ξ + ϑ₂ ∈ T.Ω)
    (hξ₁₂ : ξ + ϑ₁ + ϑ₂ ∈ T.Ω) :
    T.f (ξ + ϑ₁) + T.f (ξ + ϑ₂) ≤ T.f ξ + T.f (ξ + ϑ₁ + ϑ₂) := by
  sorry

/-- Lemma G.1 (Four-point identity). The array f̄ obtained by counting slots in
the three runs satisfies (G.2) for every choice of four ordered slots outside X. -/
theorem fourPointIdentity (T : Table) (hp : 2 ≤ T.p) :
    FourPoint T.p T.m T.fbar := by
  sorry

/-- Equation (G.2) (Four-point identity). For the fixed X and a < b < c < d of
Lemma G.1, pairing ac with bd gives the smaller of the other two sums. -/
theorem fourPointEquation (T : Table) (X : Finset ℕ) (a b c d : ℕ)
    (h : FourSlots T.p T.m X a b c d) :
    let F := pairValue T.fbar X
    F a c + F b d = min (F a b + F c d) (F a d + F b c) := by
  sorry

/-- Lemma G.2 (Values on staircase sets determine the array). Two real arrays
satisfying (G.2) and agreeing on all J(A,B) agree on every p-set. -/
theorem staircaseSetsDetermineArray (p m : ℕ) (f f' : Finset ℕ → ℝ)
    (hf : FourPoint p m f) (hf' : FourPoint p m f')
    (h : ∀ A ≤ m, ∀ B ≤ p, f (staircase p A B) = f' (staircase p A B)) :
    ∀ J, SlotSet p m J → f J = f' J := by
  sorry

/-- Lemma G.3 (Corner values). Taking differences at the two corners of each
arc bijects normalized real corner values with grid circulations, with integral
corner values corresponding exactly to integral circulations. -/
theorem cornerValues (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    Set.BijOn (differences (p := p) (m := m)) {Y | Normalized p m Y} {y | Circulation y} ∧
    ∀ Y, Normalized p m Y →
      (IntegralValues (differences (p := p) (m := m) Y) ↔ IntegralValues Y) := by
  sorry

/-- Equation (G.3) (Boundary values). For a circulation and its corner values,
the boundary starts and ends at zero. Its increments are the entry values
followed by the negatives of the exit values. -/
theorem planarBoundaryValues (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (y : Arc p m → ℝ) (hy : Circulation y) (Y : ℕ × ℕ → ℝ)
    (hY : Normalized p m Y) (h : differences Y = y) :
    let c := boundaryCorner p
    Y (c 0) = 0 ∧ Y (c (p + m)) = 0 ∧
    (∀ s : Fin p, Y (c (s.val + 1)) - Y (c s.val) = y (entry hm s)) ∧
    (∀ a : Fin m, Y (c (p + a.val + 1)) - Y (c (p + a.val)) = -y (exit hp a)) := by
  sorry

/-- Lemma G.4 (Flows and slot sets). Every flow selects p slots and decomposes
into vertex-disjoint directed paths from used entries to used exits. Every
p-set is selected by some flow. -/
theorem flowsAndSlotSets (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (∀ y : Arc p m → ℤ, Flow y → (selected y).card = p ∧ PathDecomposition y) ∧
    (∀ J, SlotSet p m J → ∃ y : Arc p m → ℤ, Flow y ∧ selected y = J) := by
  sorry

/-- Lemma G.5 (No alternating ends). The ends of two vertex-disjoint paths in
the underlying undirected grid cannot alternate in slot order. -/
theorem noAlternatingEnds (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (Q Q' : GridPath p m) (s₁ s₂ s₃ s₄ : Fin (p + m))
    (hQ : Q.Joins s₁ s₂) (hQ' : Q'.Joins s₃ s₄)
    (hd : Disjoint (Set.range Q.vertex) (Set.range Q'.vertex))
    (h₁₂ : s₁ < s₂) (h₃₄ : s₃ < s₄) :
    ¬ (s₁ < s₃ ∧ s₃ < s₂ ∧ s₂ < s₄) ∧ ¬ (s₃ < s₁ ∧ s₁ < s₄ ∧ s₄ < s₂) := by
  sorry

/-- Lemma G.6 (Least flow costs satisfy the identity). For arbitrary real arc
costs γ, the least costs f̄′ satisfy the four-point identity (G.2). -/
theorem leastFlowCostsSatisfyIdentity (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (γ : Arc p m → ℝ) : FourPoint p m (leastFlowCost γ) := by
  sorry

/-- Lemma G.7 (Staircase sets have one flow). Exactly one flow selects J(A,B).
Its arcs of value one are the paths Qₛ with bends at (p − B + s, A − s + 1)
for s from 1 to min(A,B). -/
theorem staircaseSetsHaveOneFlow (p m : ℕ) (_hp : 1 ≤ p) (_hm : 1 ≤ m)
    (A B : ℕ) (hA : A ≤ m) (hB : B ≤ p) :
    ∃ y : Arc p m → ℤ, (Flow y ∧ selected y = staircase p A B) ∧
      (∀ y' : Arc p m → ℤ, Flow y' ∧ selected y' = staircase p A B → y' = y) ∧
      ∀ e, y e = 1 ↔ ∃ s, 1 ≤ s ∧ s ≤ min A B ∧ OnStaircasePath A B s e := by
  sorry

/-- Lemma G.8 (The least flow costs are the table values). With the prices
from ϖ, the least cost of selecting any p-set J equals f(ξ(J)) − f₀. -/
theorem leastFlowCostsAreTableValues (T : Table) (hp : 1 ≤ T.p) (hm : 1 ≤ T.m) :
    ∀ J, SlotSet T.p T.m J → leastFlowCost (fun e ↦ (T.cost e : ℝ)) J = T.fbar J := by
  sorry

end GroupOptimization.DeltaModularIP
