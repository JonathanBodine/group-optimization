import Challenges.DeltaModularIP.Shared.RootInequalities
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.FlowScalar.Array
import GroupOptimization.DeltaModularIP.PlanarNetworksForCheapestCosts.Normalization

/-!
# Appendix G. Planar networks for the cheapest costs

Slots are numbered from zero, so `range p` is the paper's [p]. Coordinates 0, 1, 2 of a
trace stand for 1, 2, 3. We only evaluate an array on sets of the specified size.
-/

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
  exact T.roots ξ hξ ϑ₁ ϑ₂ h₁ h₂ h hξ₁₂ (fun _ ↦ ⟨hξ₁, hξ₂⟩)

open Shared

private theorem fourPointIdentity_aux_quad {p m a b c d : ℕ} {X : Finset ℕ}
    (h : FourSlots p m X a b c d) : FlowScalar.Quad p m X a b c d :=
  ⟨h.inside, h.count, h.ab, h.bc, h.cd, h.bound, h.outside.1, h.outside.2.1,
    h.outside.2.2.1, h.outside.2.2.2⟩

private def fourPointIdentity_aux_layout (T : Table) : FlowScalar.Layout :=
  ⟨T.l, T.n, T.p, T.m, fun ξ ↦ (T.f ξ).untopD 0⟩

private theorem fourPointIdentity_aux_trace (T : Table) {S : Finset ℕ}
    (hs : SlotSet T.p T.m S) :
    T.trace S = (fourPointIdentity_aux_layout T).key S ∧ T.trace S ∈ T.Ω := by
  let L := fourPointIdentity_aux_layout T
  obtain ⟨ξ, hξ⟩ := T.nonempty
  obtain ⟨hw, h⟩ := (T.box ξ).mp hξ
  change ξ 0 + ξ 1 + ξ 2 = 0 at hw
  have size : T.p + T.m = T.totalSlots ∧ T.l 0 + T.l 1 + T.l 2 + (T.p : ℤ) = 0 := by
    have := h 0
    have := h 1
    have := h 2
    unfold Table.m Table.p Table.totalSlots
    omega
  have buckets (i : Fin 3) : S ∩ T.run i = L.bucket S i := by
    ext k
    rw [mem_inter, FlowScalar.Layout.bucket, mem_filter]
    refine and_congr_right fun hk ↦ ?_
    have bound := mem_range.mp (hs.1 hk)
    rw [size.1, Table.totalSlots] at bound
    have e₀ : Iio (0 : Fin 3) = (∅ : Finset (Fin 3)) := by decide
    have e₁ : Iio (1 : Fin 3) = ({0} : Finset (Fin 3)) := by decide
    have e₂ : Iio (2 : Fin 3) = ({0,1} : Finset (Fin 3)) := by decide
    fin_cases i <;>
      simp [Table.run, e₀, e₁, e₂, L, fourPointIdentity_aux_layout, FlowScalar.Layout.block] <;>
      split_ifs <;> simp <;> omega
  refine ⟨?_, (T.box _).mpr ⟨?_, ?_⟩⟩
  · funext i
    rw [Table.trace, buckets]
    rfl
  · have eq := L.partition S
    rw [hs.2] at eq
    change T.trace S 0 + T.trace S 1 + T.trace S 2 = 0
    simp only [Table.trace, buckets]
    omega
  intro i
  have upper := card_le_card (show S ∩ T.run i ⊆ T.run i from inter_subset_right)
  have len : (T.run i).card = T.n i := by simp [Table.run]
  unfold Table.trace
  omega

open Shared.FlowScalar (unit) in
private theorem fourPointIdentity_aux_ineq (T : Table) (x : Triple) (i j k : Fin 3)
    (h₀ : x + unit i + unit i ∈ T.Ω) (h₁ : x + unit i + unit j ∈ T.Ω)
    (h₂ : x + unit i + unit k ∈ T.Ω) (h₃ : x + unit j + unit k ∈ T.Ω) :
    let g := fun u v ↦ (T.f (x + unit u + unit v)).untopD 0
    g i j + g i k ≤ g i i + g j k := by
  by_cases hj : j = i
  · subst j
    exact le_rfl
  by_cases hk : k = i
  · subst k
    dsimp
    rw [add_right_comm x (unit j), add_comm]
  have tr (l : Fin 3) (hl : l ≠ i) : UnitTransfer (unit l - unit i) := by
    clear * - hl
    simp only [SignedCycles.Transfer, UnitTransferOrZero, W, Set.mem_ofPred_eq]
    fin_cases i <;> fin_cases l <;> first | contradiction | decide
  have hd : unit j - unit i = unit k - unit i ∨ (unit j - unit i) ⬝ᵥ (unit k - unit i) = 1 := by
    by_cases e : j = k
    · exact .inl (by rw [e])
    right
    clear * - hj hk e
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide
  have root := planarRootInequality T _ _ _ (tr j hj) (tr k hk) hd h₀
  rw [show x + unit i + unit i + (unit j - unit i) = x + unit i + unit j by abel,
      show x + unit i + unit i + (unit k - unit i) = x + unit i + unit k by abel,
      show x + unit i + unit j + (unit k - unit i) = x + unit j + unit k by abel] at root
  have r := root h₁ h₂ h₃
  have fin (u : Triple) (hu : u ∈ T.Ω) : T.f u = ↑((T.f u).untopD 0) := by
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp ((T.finite u).mpr hu)
    rw [← hz, WithTop.untopD_coe]
  rw [fin _ h₀, fin _ h₁, fin _ h₂, fin _ h₃, ← WithTop.coe_add, ← WithTop.coe_add,
    WithTop.coe_le_coe] at r
  exact r

open Shared.FlowScalar (unit) in
/-- Lemma G.1 (Four-point identity). The array f̄ obtained by counting slots in
the three runs satisfies (G.2) for every choice of four ordered slots outside X. -/
theorem fourPointIdentity (T : Table) (hp : 2 ≤ T.p) :
    FourPoint T.p T.m T.fbar := by
  clear hp
  intro X a b c d h
  have q := fourPointIdentity_aux_quad h
  let L := fourPointIdentity_aux_layout T
  let x := L.key X
  let g := fun i j ↦ (T.f (x + unit i + unit j)).untopD 0
  have comm (i j : Fin 3) : x + unit i + unit j = x + unit j + unit i := add_right_comm ..
  have symm (i j) : g i j = g j i := by unfold g; rw [comm]
  have pair {s t : ℕ} (lt : s < t) (hs : s ∉ X) (ht : t ∉ X)
      (slots : SlotSet T.p T.m (insert s (insert t X))) :
      pairValue T.fbar X s t = g (L.block s) (L.block t) -
        (T.f (T.trace (range T.p))).untopD 0 ∧
      x + unit (L.block s) + unit (L.block t) ∈ T.Ω := by
    obtain ⟨eq, mem⟩ := fourPointIdentity_aux_trace T slots
    have key : L.key (insert s (insert t X)) = L.key X + unit (L.block s) + unit (L.block t) := by
      funext i
      simp only [Pi.add_apply, FlowScalar.Layout.key_sum, sum_insert (show s ∉ insert t X by simp [lt.ne, hs]),
        sum_insert ht]
      ring
    have e := eq.trans key
    rw [pairValue, Table.fbar, e]
    rw [e] at mem
    exact ⟨rfl, mem⟩
  obtain ⟨eab, mab⟩ := pair q.ab q.na q.nb q.left
  obtain ⟨eac, mac⟩ := pair (q.ab.trans q.bc) q.na q.nc q.ac
  obtain ⟨ead, mad⟩ := pair (q.ab.trans (q.bc.trans q.cd)) q.na q.nd q.ad
  obtain ⟨ebc, mbc⟩ := pair q.bc q.nb q.nc q.mid
  obtain ⟨ebd, mbd⟩ := pair (q.bc.trans q.cd) q.nb q.nd q.bd
  obtain ⟨ecd, mcd⟩ := pair q.cd q.nc q.nd q.right
  dsimp only
  rw [eab, eac, ead, ebc, ebd, ecd]
  have ab := L.block_mono q.ab.le
  have bc := L.block_mono q.bc.le
  have cd := L.block_mono q.cd.le
  have rep : L.block a = L.block b ∨ L.block b = L.block c ∨ L.block c = L.block d := by
    omega
  rcases rep with e | e | e
  · rw [e] at mab mac mad ⊢
    have le : g (L.block b) (L.block c) + g (L.block b) (L.block d) ≤
        g (L.block b) (L.block b) + g (L.block c) (L.block d) :=
      fourPointIdentity_aux_ineq T x _ _ _ mab mac mad mcd
    omega
  · rw [e] at mab mbc ⊢
    rw [comm] at mab
    have le : g (L.block c) (L.block a) + g (L.block c) (L.block d) ≤
        g (L.block c) (L.block c) + g (L.block a) (L.block d) :=
      fourPointIdentity_aux_ineq T x _ _ _ mbc mab mcd mad
    rw [symm (L.block c) (L.block a)] at le
    omega
  · rw [e] at mcd ⊢
    rw [comm] at mad mbd
    have le : g (L.block d) (L.block a) + g (L.block d) (L.block b) ≤
        g (L.block d) (L.block d) + g (L.block a) (L.block b) :=
      fourPointIdentity_aux_ineq T x _ _ _ mcd mad mbd mab
    rw [symm (L.block d) (L.block a), symm (L.block d) (L.block b)] at le
    omega

/-- Equation (G.2) (Four-point identity). For the fixed X and a < b < c < d of
Lemma G.1, pairing ac with bd gives the smaller of the other two sums. -/
theorem fourPointEquation (T : Table) (X : Finset ℕ) (a b c d : ℕ)
    (h : FourSlots T.p T.m X a b c d) :
    let F := pairValue T.fbar X
    F a c + F b d = min (F a b + F c d) (F a d + F b c) := by
  exact fourPointIdentity T (by have := h.count; omega) X a b c d h

section
open Shared.FlowScalar

variable {p m : ℕ} {V W : Finset ℕ → ℝ}
  (hv : ∀ ⦃X a b c d⦄, Quad p m X a b c d →
    V (addPair X a c) + V (addPair X b d) =
      min (V (addPair X a b) + V (addPair X c d)) (V (addPair X a d) + V (addPair X b c)))
  (hw : ∀ ⦃X a b c d⦄, Quad p m X a b c d →
    W (addPair X a c) + W (addPair X b d) =
      min (W (addPair X a b) + W (addPair X c d)) (W (addPair X a d) + W (addPair X b c)))
  (eq : ∀ r ≤ p, ∀ a ≤ m, V (rect p r a) = W (rect p r a))

-- Scan the initial block, the gap, and the last occupied position.
include hv hw eq in
private theorem staircaseSetsDetermineArray_aux_scan (a b d : ℕ) (S : Finset ℕ) (slots : Slots p m S)
    (ab : a ≤ b) (stop : d ≤ p+m)
    (before : ∀ i < a, i ∈ S) (gap : ∀ i, a ≤ i → i < b → i ∉ S)
    (after : ∀ i ∈ S, i < d) : V S = W S := by
  by_cases reach : d ≤ b
  · have same : S = range a := by
      ext i
      rw [mem_range]
      exact ⟨fun h ↦ by have := after i h; exact lt_of_not_ge fun hi ↦ gap i hi (by omega) h,
        before i⟩
    have e := slots.2
    rw [same,card_range] at e
    simpa [rect,same,e] using eq 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  by_cases hb : b ∈ S
  · by_cases h : a = b
    · exact staircaseSetsDetermineArray_aux_scan (a+1) (a+1) d S slots le_rfl stop
        (fun i hi ↦ if e : i = b then e.symm ▸ hb else before i (by omega))
        (fun _ h g ↦ False.elim (by omega)) after
    by_cases hd : d-1 ∈ S
    · by_cases cover : ∀ i, b ≤ i → i < d → i ∈ S
      · have same : S = range a ∪ Ico b d := by
          ext i
          rw [mem_union,mem_range,mem_Ico]
          constructor
          · intro hi
            have := after i hi
            by_cases small : i < a
            · exact Or.inl small
            exact Or.inr ⟨le_of_not_gt fun g ↦ gap i (by omega) g hi,this⟩
          exact fun g ↦ g.elim (before i) (fun h ↦ cover _ h.1 h.2)
        have e := slots.2
        have dis : Disjoint (range a) (Ico b d) :=
          disjoint_left.mpr fun i u v ↦ by simp at u v; omega
        rw [same,card_union_of_disjoint dis,card_range,Nat.card_Ico] at e
        have r : S = rect p (p-a) (b-a) := by
          rw [same,rect,show p-(p-a) = a by omega,show a+(b-a) = b by omega,
            show p+(b-a) = d by omega]
        rw [r]
        exact eq _ (by omega) _ (by omega)
      push Not at cover
      obtain ⟨c,bc,cd,nc⟩ := cover
      have bc' : b < c := lt_of_le_of_ne bc fun e ↦ nc (e ▸ hb)
      have cd' : c < d-1 := by
        have ne : c ≠ d-1 := fun e ↦ nc (e.symm ▸ hd)
        omega
      let X := (S.erase b).erase (d-1)
      have q : Quad p m X a b c (d-1) := by
        refine ⟨(erase_subset _ _).trans ((erase_subset _ _).trans slots.1),?_,
          by omega,bc',cd',by omega,?_,?_,?_,?_⟩
        · have mem : d-1 ∈ S.erase b := mem_erase.mpr ⟨by omega,hd⟩
          have := slots.2
          unfold X
          rw [card_erase_of_mem mem,card_erase_of_mem hb]
          have := card_pos.mpr ⟨_,mem⟩
          rw [card_erase_of_mem hb] at this
          omega
        · simp [X,gap a le_rfl (by omega)]
        · simp [X]
        · simp [X,nc]
        simp [X]
      have prefixX (i) (hi : i < a) : i ∈ X :=
        mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,before i hi⟩⟩
      have endX (i) (hi : i ∈ X) : i < d-1 := by
        obtain ⟨ne,hi⟩ := mem_erase.mp hi
        have := after i (mem_erase.mp hi).2
        omega
      have initial (u) (hu : u < d) (valid : Slots p m (addPair X a u)) :
          V (addPair X a u) = W (addPair X a u) := by
        refine staircaseSetsDetermineArray_aux_scan (a+1) (a+1) d _ valid le_rfl stop ?_ (fun _ h g ↦ False.elim (by omega)) ?_
        · intro i hi
          by_cases e : i = a
          · simp [addPair,e]
          exact mem_insert_of_mem (mem_insert_of_mem (prefixX i (by omega)))
        intro i hi
        simp only [addPair,mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · omega
        · omega
        have := endX i hi
        omega
      have mid : V (addPair X b c) = W (addPair X b c) := by
        refine staircaseSetsDetermineArray_aux_scan a b (d-1) _ q.mid ab (by omega)
          (fun i hi ↦ mem_insert_of_mem (mem_insert_of_mem (prefixX i hi))) ?_ ?_
        · intro i lo hi
          simp [addPair,X,gap i lo hi,show i ≠ b by omega,show i ≠ c by omega]
        intro i hi
        simp only [addPair,mem_insert] at hi
        rcases hi with rfl | rfl | hi <;> [omega;omega;exact endX i hi]
      have right : V (addPair X c (d-1)) = W (addPair X c (d-1)) := by
        refine staircaseSetsDetermineArray_aux_scan a (b+1) d _ q.right (by omega) stop
          (fun i hi ↦ mem_insert_of_mem (mem_insert_of_mem (prefixX i hi))) ?_ ?_
        · intro i lo hi
          by_cases e : i = b
          · simp [addPair,X,e,show b ≠ c by omega,show b ≠ d-1 by omega]
          simp [addPair,X,gap i lo (by omega),show i ≠ c by omega,show i ≠ d-1 by omega]
        intro i hi
        simp only [addPair,mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · omega
        · omega
        have := endX i hi
        omega
      have same : addPair X b (d-1) = S := by
        unfold addPair X
        rw [insert_erase (mem_erase.mpr ⟨by omega,hd⟩),insert_erase hb]
      have val := hv q
      rw [initial c cd q.ac,initial b (by omega) q.left,initial _ (by omega) q.ad,
        right,mid,← hw q,same] at val
      exact add_left_cancel val
    exact staircaseSetsDetermineArray_aux_scan a b (d-1) S slots ab (by omega) before gap fun i hi ↦ by
      have := after i hi
      have : i ≠ d-1 := fun e ↦ hd (e ▸ hi)
      omega
  exact staircaseSetsDetermineArray_aux_scan a (b+1) d S slots (by omega) stop before
    (fun i lo hi ↦ if e : i = b then e.symm ▸ hb else gap i lo (by omega)) after
termination_by (p+m-a,d,p+m-b)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

end

/-- Lemma G.2 (Values on staircase sets determine the array). Two real arrays
satisfying (G.2) and agreeing on all J(A,B) agree on every p-set. -/
theorem staircaseSetsDetermineArray (p m : ℕ) (f f' : Finset ℕ → ℝ)
    (hf : FourPoint p m f) (hf' : FourPoint p m f')
    (h : ∀ A ≤ m, ∀ B ≤ p, f (staircase p A B) = f' (staircase p A B)) :
    ∀ J, SlotSet p m J → f J = f' J := by
  intro S hS
  have slots {X a b c d} (q : FlowScalar.Quad p m X a b c d) : FourSlots p m X a b c d :=
    ⟨q.inside, q.count, q.ab, q.bc, q.cd, q.stop, q.na, q.nb, q.nc, q.nd⟩
  exact staircaseSetsDetermineArray_aux_scan (V := f) (W := f')
    (fun {_ _ _ _ _} q ↦ hf _ _ _ _ _ (slots q))
    (fun {_ _ _ _ _} q ↦ hf' _ _ _ _ _ (slots q))
    (fun B hB A hA ↦ h A hA B hB) 0 0 (p+m) S hS le_rfl le_rfl
    (fun _ g ↦ False.elim (by omega)) (fun _ _ g ↦ False.elim (by omega))
    (fun _ hi ↦ mem_range.mp (hS.1 hi))

section
-- Cell balances, extended by zero outside the grid.
private def cornerValues_aux_unit (u v : Vertex) : ℝ := if u = v then 1 else 0

variable {p m : ℕ} (x : Arc p m → ℝ)

private def cornerValues_aux_line (r a : ℕ) (i : Fin 3) : ℝ :=
  if hr : r < p then if ha : a < m then x (⟨r,hr⟩,⟨a,ha⟩,i) else 0 else 0

private theorem cornerValues_aux_line_at (r : Fin p) (a : Fin m) (i : Fin 3) :
    cornerValues_aux_line x r a i = x (r,a,i) := by simp [cornerValues_aux_line]

private theorem cornerValues_aux_outside (r a : ℕ) (i : Fin 3) (h : p ≤ r ∨ m ≤ a) :
    cornerValues_aux_line x r a i = 0 := by
  unfold cornerValues_aux_line
  split_ifs <;> first | rfl | omega

private def cornerValues_aux_atNode (u : Vertex) (f : ℕ → ℕ → Vertex) (i : Fin 3) :=
  ∑ r : Fin p, ∑ a : Fin m, cornerValues_aux_unit (f r a) u * x (r,a,i)

private theorem cornerValues_aux_off {u : Vertex} {f : ℕ → ℕ → Vertex} (i : Fin 3)
    (ne : ∀ r < p, ∀ a < m, f r a ≠ u) : cornerValues_aux_atNode x u f i = 0 :=
  sum_eq_zero fun r _ ↦ sum_eq_zero fun a _ ↦ by simp [cornerValues_aux_unit,ne _ r.isLt _ a.isLt]

private theorem cornerValues_aux_one {u : Vertex} {f : ℕ → ℕ → Vertex} (i : Fin 3) (s b : ℕ)
    (eq : ∀ r < p, ∀ a < m, f r a = u ↔ r = s ∧ a = b) :
    cornerValues_aux_atNode x u f i = cornerValues_aux_line x s b i := by
  unfold cornerValues_aux_atNode cornerValues_aux_line
  split_ifs with hs hb
  · rw [sum_eq_single (⟨s,hs⟩ : Fin p),sum_eq_single (⟨b,hb⟩ : Fin m)]
    · simp [cornerValues_aux_unit,eq s hs b hb]
    · exact fun c _ ne ↦ by simp [cornerValues_aux_unit,eq s hs c c.isLt,show c.val ≠ b from
        fun e ↦ ne (Fin.ext e)]
    · simp
    · exact fun t _ ne ↦ sum_eq_zero fun c _ ↦ by simp [cornerValues_aux_unit,eq t t.isLt c c.isLt,
        show t.val ≠ s from fun e ↦ ne (Fin.ext e)]
    simp
  all_goals
    exact sum_eq_zero fun r _ ↦ sum_eq_zero fun a _ ↦ by
      have ne : ¬(r.val = s ∧ a.val = b) := by omega
      simp [cornerValues_aux_unit,eq r r.isLt a a.isLt,ne]

private def cornerValues_aux_atCell (b : Bool) (r a : ℕ) : Vertex := .inr (b,r,a)
private def cornerValues_aux_down (p r a : ℕ) := south p r a

private theorem cornerValues_aux_split_net (u : Vertex) :
    net x u =
      cornerValues_aux_atNode x u (cornerValues_aux_atCell false) 0 -
        cornerValues_aux_atNode x u (west p) 0 +
      (cornerValues_aux_atNode x u (cornerValues_aux_down p) 1 -
        cornerValues_aux_atNode x u (cornerValues_aux_atCell true) 1) +
      (cornerValues_aux_atNode x u (cornerValues_aux_atCell true) 2 -
        cornerValues_aux_atNode x u (cornerValues_aux_atCell false) 2) := by
  simp only [net,cornerValues_aux_unit,tail,head,cornerValues_aux_atNode,
    cornerValues_aux_atCell,cornerValues_aux_down,Fintype.sum_prod_type,Fin.sum_univ_three,
    sub_mul,sum_add_distrib,sum_sub_distrib]
  rw [sub_add_sub_comm, sub_add_sub_comm]
  rfl

private theorem cornerValues_aux_net_input (r a : ℕ) :
    net x (.inr (false,r,a)) =
      cornerValues_aux_line x r a 0 + cornerValues_aux_line x (r+1) a 1 - cornerValues_aux_line x r a 2 := by
  rw [cornerValues_aux_split_net, cornerValues_aux_one x 0 r a, cornerValues_aux_off x 0,
      cornerValues_aux_one x 1 (r+1) a, cornerValues_aux_off x 1, cornerValues_aux_off x 2,
      cornerValues_aux_one x 2 r a]
  · ring
  all_goals
    intro i hi j hj
    simp [cornerValues_aux_atCell,cornerValues_aux_down,south,west,ite_eq_iff]
  omega

private theorem cornerValues_aux_net_output (r a : ℕ) :
    net x (.inr (true,r,a)) =
      cornerValues_aux_line x r a 2 - cornerValues_aux_line x r a 1 - cornerValues_aux_line x r (a+1) 0 := by
  rw [cornerValues_aux_split_net, cornerValues_aux_off x 0, cornerValues_aux_one x 0 r (a+1),
      cornerValues_aux_off x 1, cornerValues_aux_one x 1 r a, cornerValues_aux_one x 2 r a,
      cornerValues_aux_off x 2]
  · ring
  all_goals
    intro i hi j hj
    simp [cornerValues_aux_atCell,cornerValues_aux_down,south,west,ite_eq_iff]
  omega

private theorem cornerValues_aux_net_west (k : ℕ) (h : k < p) :
    net x (.inl k) = -cornerValues_aux_line x (p-1-k) 0 0 := by
  rw [cornerValues_aux_split_net, cornerValues_aux_off x 0, cornerValues_aux_one x 0 (p-1-k) 0,
      cornerValues_aux_off x 1, cornerValues_aux_off x 1, cornerValues_aux_off x 2,
      cornerValues_aux_off x 2]
  · ring
  all_goals
    intro i hi j hj
    simp [cornerValues_aux_atCell,cornerValues_aux_down,south,west,ite_eq_iff]
  all_goals omega

private theorem cornerValues_aux_net_south (k : ℕ) :
    net x (.inl (p+k)) = cornerValues_aux_line x 0 k 1 := by
  rw [cornerValues_aux_split_net, cornerValues_aux_off x 0, cornerValues_aux_off x 0,
      cornerValues_aux_one x 1 0 k, cornerValues_aux_off x 1, cornerValues_aux_off x 2,
      cornerValues_aux_off x 2]
  · ring
  all_goals
    intro i hi j hj
    simp [cornerValues_aux_atCell,cornerValues_aux_down,south,west,ite_eq_iff]
  omega

private theorem cornerValues_aux_integrate (cons : Circulation x) :
    ∃ Y, Normalized p m Y ∧ differences Y = x := by
  let U := fun r a ↦ ∑ i ∈ range r, cornerValues_aux_line x i a 0
  let H := fun r a ↦ U p a - U r a
  have west (r a) : cornerValues_aux_line x r a 0 = H r a - H (r+1) a := by simp [H,U,sum_range_succ]
  have bound (r a) (g : p ≤ r ∨ m ≤ a) : H r a = 0 := by
    rcases g with g | g
    · induction r, g using Nat.le_induction with
      | base => simp [H]
      | succ r hr ih =>
        have e := west r a
        rw [cornerValues_aux_outside _ _ _ _ (.inl hr),ih] at e
        linarith
    simp [H,U,cornerValues_aux_outside x _ _ _ (.inr g)]
  have south (r a) : cornerValues_aux_line x r a 1 = H r a - H r (a+1) := by
    let G := fun r ↦ H r a - H r (a+1) - cornerValues_aux_line x r a 1
    have same (r) : G r = G 0 := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [← ih]
        have i := cons false r a
        have o := cons true r a
        rw [cornerValues_aux_net_input,west] at i
        rw [cornerValues_aux_net_output,west] at o
        unfold G
        linarith
    have g := (same r).trans (same p).symm
    unfold G at g
    rw [cornerValues_aux_outside _ _ _ _ (.inl (le_refl p)),bound _ _ (.inl (le_refl p)),
      bound _ _ (.inl (le_refl p))] at g
    linarith
  have diag (r a) : cornerValues_aux_line x r a 2 = H r a - H (r+1) (a+1) := by
    have i := cons false r a
    rw [cornerValues_aux_net_input,west,south] at i
    linarith
  refine ⟨fun z ↦ H z.1 z.2, bound, ?_⟩
  funext e
  rcases e with ⟨r,a,i⟩
  have he := west r a
  have hs := south r a
  have hi := diag r a
  simp only [cornerValues_aux_line_at] at he hs hi
  fin_cases i <;> simp [differences,arcCorners,he,hs,hi]

private theorem cornerValues_aux_lines {Y : ℕ × ℕ → ℝ} (h : Normalized p m Y) (r a : ℕ) :
    let y := differences (p := p) (m := m) Y
    cornerValues_aux_line y r a 0 = Y (r,a) - Y (r+1,a) ∧
    cornerValues_aux_line y r a 1 = Y (r,a) - Y (r,a+1) ∧
    cornerValues_aux_line y r a 2 = Y (r,a) - Y (r+1,a+1) := by
  by_cases u : p ≤ r ∨ m ≤ a
  · simp [cornerValues_aux_outside _ r a _ u, h r a u, h (r+1) a (by omega), h r (a+1) (by omega),
      h (r+1) (a+1) (by omega)]
  simp [cornerValues_aux_line,differences,arcCorners,show r < p by omega,show a < m by omega]

private theorem cornerValues_aux_recover {Y : ℕ × ℕ → ℝ} (h : Normalized p m Y) (r a : ℕ) :
    Y (r,a) = ∑ i ∈ range p, cornerValues_aux_line (differences (p := p) (m := m) Y) (r+i) a 0 := by
  simp_rw [fun i ↦ (cornerValues_aux_lines h (r+i) a).1, Nat.add_assoc]
  rw [sum_range_sub' (fun i ↦ Y (r+i,a))]
  simp [h (r+p) a (.inl (by omega))]

end

/-- Lemma G.3 (Corner values). Taking differences at the two corners of each
arc bijects normalized real corner values with grid circulations, with integral
corner values corresponding exactly to integral circulations. -/
theorem cornerValues (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    Set.BijOn (differences (p := p) (m := m)) {Y | Normalized p m Y} {y | Circulation y} ∧
    ∀ Y, Normalized p m Y →
      (IntegralValues (differences (p := p) (m := m) Y) ↔ IntegralValues Y) := by
  clear hp hm
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro Y hY b r a
    change Normalized p m Y at hY
    cases b
    · rw [cornerValues_aux_net_input, (cornerValues_aux_lines hY _ _).1,
        (cornerValues_aux_lines hY _ _).2.1, (cornerValues_aux_lines hY _ _).2.2]
      ring
    rw [cornerValues_aux_net_output, (cornerValues_aux_lines hY _ _).2.2,
        (cornerValues_aux_lines hY _ _).2.1, (cornerValues_aux_lines hY _ _).1]
    ring
  · intro Y hY Z hZ eq
    funext z
    rcases z with ⟨r,a⟩
    rw [cornerValues_aux_recover (p := p) (m := m) hY r a,
        cornerValues_aux_recover (p := p) (m := m) hZ r a, eq]
  · intro y hy
    exact cornerValues_aux_integrate y hy
  intro Y hY
  constructor
  · intro h z
    choose f hf using h
    rcases z with ⟨r,a⟩
    rw [cornerValues_aux_recover hY r a]
    refine ⟨∑ i ∈ range p, FlowScalar.line f (r+i) a 0, ?_⟩
    rw [Int.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold cornerValues_aux_line FlowScalar.line
    split_ifs <;> simp [hf]
  intro h e
  obtain ⟨u, hu⟩ := h (arcCorners e).1
  obtain ⟨v, hv⟩ := h (arcCorners e).2
  exact ⟨u - v, by rw [differences, hu, hv, Int.cast_sub]⟩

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
  subst y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [boundaryCorner] using hY p 0 (.inl le_rfl)
  · simpa [boundaryCorner] using hY 0 m (.inr le_rfl)
  · intro s
    change Y (boundaryCorner p (s.val+1)) - Y (boundaryCorner p s.val) =
      Y (s.rev.val,0) - Y (s.rev.val+1,0)
    have e : s.rev.val = p - (s.val+1) := by rw [Fin.val_rev]
    rw [e, show p - (s.val + 1) + 1 = p - s.val by omega]
    simp [boundaryCorner, Nat.sub_eq_zero_of_le s.isLt.le, Nat.sub_eq_zero_of_le s.isLt]
  intro a
  change Y (boundaryCorner p (p+a.val+1)) - Y (boundaryCorner p (p+a.val)) =
    -(Y (0,a.val) - Y (0,a.val+1))
  rw [neg_sub]
  simp [boundaryCorner, Nat.add_assoc]

section

variable {p m : ℕ}

private def flowsAndSlotSets_aux_flux (d : Arc p m → ℤ) (e : Arc p m) (v : Vertex) :=
  FlowScalar.inc tail head e v * d e

private def flowsAndSlotSets_aux_cut (d : Arc p m → ℤ) (S : Finset (Arc p m)) (v : Vertex) :=
  ∑ e ∈ S, flowsAndSlotSets_aux_flux d e v

/-- Any subset of the oriented difference arcs has net inflow between −1 and 1.
At an interior vertex there are three incident arcs and their signed sum is zero. -/
private theorem flowsAndSlotSets_aux_bound {d : Arc p m → ℤ} (hd : ∀ e, -1 ≤ d e ∧ d e ≤ 1)
    (hc : Circulation d) (S : Finset (Arc p m)) (v : Vertex) :
    -1 ≤ flowsAndSlotSets_aux_cut d S v ∧ flowsAndSlotSets_aux_cut d S v ≤ 1 := by
  let z (e : Arc p m) := if e ∈ S then d e else 0
  have part (r a i) :
      -1 ≤ FlowScalar.line d r a i ∧ FlowScalar.line d r a i ≤ 1 ∧
      (FlowScalar.line z r a i = 0 ∨ FlowScalar.line z r a i = FlowScalar.line d r a i) := by
    unfold FlowScalar.line z
    split_ifs <;> simp [hd]
  have eq : flowsAndSlotSets_aux_cut d S v = FlowScalar.net FlowScalar.tail FlowScalar.head z v := by
    change _ = ∑ e, FlowScalar.inc tail head e v * z e
    simp [flowsAndSlotSets_aux_cut,flowsAndSlotSets_aux_flux,z,mul_ite]
  rw [eq]
  rcases v with k | ⟨b,r,a⟩
  · by_cases h : k < p
    · rw [FlowScalar.net_west z _ h]
      have := part (p-1-k) 0 0
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [FlowScalar.net_south]
    have := part 0 k 1
    omega
  have h : FlowScalar.net FlowScalar.tail FlowScalar.head d (.inr (b,r,a)) = 0 := hc b r a
  have := part r a 2
  cases b
  · rw [FlowScalar.net_input] at h ⊢
    have := part r a 0
    have := part (r+1) a 1
    omega
  rw [FlowScalar.net_output] at h ⊢
  have := part r a 1
  have := part r (a+1) 0
  omega

private theorem flowsAndSlotSets_aux_push (u : Vertex) (e : Arc p m) (Q : GridPath p m)
    (hu : u ∉ Set.range Q.vertex) (he : s(tail e, head e) = s(u,Q.vertex 0)) :
    ∃ P : GridPath p m, P.vertex 0 = u ∧
      P.vertex (Fin.last P.length) = Q.vertex (Fin.last Q.length) ∧
      (∀ w, w ∈ Set.range P.vertex ↔ w = u ∨ w ∈ Set.range Q.vertex) ∧
      (∀ f, f ∈ Set.range P.arc ↔ f = e ∨ f ∈ Set.range Q.arc) ∧
      (tail e = u ∧ head e = Q.vertex 0 →
        (∀ i, tail (Q.arc i) = Q.vertex i.castSucc ∧ head (Q.arc i) = Q.vertex i.succ) →
        ∀ i, tail (P.arc i) = P.vertex i.castSucc ∧ head (P.arc i) = P.vertex i.succ) := by
  let v : Fin (Q.length+2) ↪ Vertex :=
    ⟨Fin.cons u Q.vertex, Fin.cons_injective_of_injective hu Q.vertex.injective⟩
  let a : Fin (Q.length+1) → Arc p m := Fin.cons e Q.arc
  have follows (i : Fin (Q.length+1)) :
      s(tail (a i),head (a i)) = s(v i.castSucc,v i.succ) := by
    cases i using Fin.cases with
    | zero => simpa [v,a] using he
    | succ i => simpa [v,a] using Q.follows i
  have rng {α : Type} {n} (x : α) (f : Fin n → α) (t : α) :
      t ∈ Set.range (Fin.cons x f : Fin (n+1) → α) ↔ t = x ∨ t ∈ Set.range f := by
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact .inl rfl
      | succ i => exact .inr ⟨i, by simp⟩
    rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    exact ⟨i.succ, by simp⟩
  refine ⟨⟨_,v,a,follows⟩, rfl, ?_, rng u Q.vertex, rng e Q.arc, ?_⟩
  · change v (Fin.last Q.length).succ = _
    simp [v]
  intro h g i
  change tail (a i) = v i.castSucc ∧ head (a i) = v i.succ
  cases i using Fin.cases with
  | zero => simpa [v,a] using h
  | succ i => simpa [a,v] using g i

/-- Follow a source until a sink is reached. Removing the path leaves no
remaining nonzero difference arc incident to any of its vertices. -/
private theorem flowsAndSlotSets_aux_peel (d : Arc p m → ℤ) (hd : ∀ e, -1 ≤ d e ∧ d e ≤ 1)
    (hc : Circulation d) (T : Finset (Arc p m)) (u : Vertex) (hu : flowsAndSlotSets_aux_cut d T u < 0) :
    ∃ (v : Vertex) (Q : GridPath p m) (R : Finset (Arc p m)),
      flowsAndSlotSets_aux_cut d T v > 0 ∧ Q.vertex 0 = u ∧ Q.vertex (Fin.last Q.length) = v ∧
      R ⊂ T ∧
      (∀ w, flowsAndSlotSets_aux_cut d R w =
         flowsAndSlotSets_aux_cut d T w + FlowScalar.unit u w - FlowScalar.unit v w) ∧
      (∀ w ∈ Set.range Q.vertex, (∃ e ∈ T, flowsAndSlotSets_aux_flux d e w ≠ 0) ∧
        ∀ e ∈ R, flowsAndSlotSets_aux_flux d e w = 0) ∧
      (∀ e, e ∈ Set.range Q.arc ↔ e ∈ T ∧ e ∉ R) ∧
      ((∀ e, 0 ≤ d e) →
        ∀ i, tail (Q.arc i) = Q.vertex i.castSucc ∧ head (Q.arc i) = Q.vertex i.succ) := by
  have ex : ∃ e ∈ T, flowsAndSlotSets_aux_flux d e u < 0 := by
    by_contra! bad
    exact hu.not_ge (sum_nonneg bad)
  obtain ⟨e,he,neg⟩ := ex
  have step : ∃ v, v ≠ u ∧ s(tail e,head e) = s(u,v) ∧
      (0 ≤ d e → tail e = u ∧ head e = v) ∧
      ∀ w, flowsAndSlotSets_aux_flux d e w = FlowScalar.unit v w - FlowScalar.unit u w := by
    have := hd e
    unfold flowsAndSlotSets_aux_flux FlowScalar.inc FlowScalar.unit at neg
    by_cases a : head e = u <;> by_cases b : tail e = u <;> simp [a,b] at neg
    · have h : d e = -1 := by omega
      exact ⟨tail e,b,Sym2.eq_iff.mpr (.inr ⟨rfl,a⟩),by omega,
        fun _ ↦ by simp [flowsAndSlotSets_aux_flux,FlowScalar.inc,a,h]⟩
    have h : d e = 1 := by omega
    exact ⟨head e,a,Sym2.eq_iff.mpr (.inl ⟨b,rfl⟩),fun _ ↦ ⟨b,rfl⟩,
      fun _ ↦ by simp [flowsAndSlotSets_aux_flux,FlowScalar.inc,b,h]⟩
  obtain ⟨v,ne,step,fwd,eq⟩ := step
  let S := T.erase e
  have delta (w) : flowsAndSlotSets_aux_cut d S w =
      flowsAndSlotSets_aux_cut d T w + FlowScalar.unit u w - FlowScalar.unit v w := by
    unfold flowsAndSlotSets_aux_cut S
    rw [← add_sum_erase T _ he,eq]
    ring
  have empty (w) (hw : flowsAndSlotSets_aux_cut d S w = 0) (h : flowsAndSlotSets_aux_flux d e w ≠ 0) :
      ∀ f ∈ S, flowsAndSlotSets_aux_flux d f w = 0 := by
    intro f hf
    have b := flowsAndSlotSets_aux_bound hd hc (insert e (S.erase f)) w
    have g := flowsAndSlotSets_aux_bound hd hc ({e,f} : Finset (Arc p m)) w
    have ef : e ≠ f := (mem_erase.mp hf).1.symm
    have en : e ∉ S := notMem_erase _ _
    unfold flowsAndSlotSets_aux_cut at hw b g
    rw [← add_sum_erase S _ hf] at hw
    rw [sum_insert (by simp [en])] at b
    rw [sum_pair ef] at g
    omega
  have gu : ∀ f ∈ S, flowsAndSlotSets_aux_flux d f u = 0 := by
    apply empty u _ neg.ne
    rw [delta]
    have := flowsAndSlotSets_aux_bound hd hc T u
    simp [FlowScalar.unit,ne]
    omega
  have gv : flowsAndSlotSets_aux_flux d e v = 1 := by simp [eq,FlowScalar.unit,ne.symm]
  have tailPath : ∃ (t : Vertex) (Q : GridPath p m) (R : Finset (Arc p m)),
      flowsAndSlotSets_aux_cut d T t > 0 ∧ Q.vertex 0 = v ∧ Q.vertex (Fin.last Q.length) = t ∧
      R ⊆ S ∧
      (∀ w, flowsAndSlotSets_aux_cut d R w =
         flowsAndSlotSets_aux_cut d S w + FlowScalar.unit v w - FlowScalar.unit t w) ∧
      (∀ w ∈ Set.range Q.vertex, (w = v ∨ ∃ f ∈ S, flowsAndSlotSets_aux_flux d f w ≠ 0) ∧
        ∀ f ∈ R, flowsAndSlotSets_aux_flux d f w = 0) ∧
      (∀ f, f ∈ Set.range Q.arc ↔ f ∈ S ∧ f ∉ R) ∧
      ((∀ f, 0 ≤ d f) →
        ∀ i, tail (Q.arc i) = Q.vertex i.castSucc ∧ head (Q.arc i) = Q.vertex i.succ) := by
    by_cases hv : 0 < flowsAndSlotSets_aux_cut d T v
    · have zero : flowsAndSlotSets_aux_cut d S v = 0 := by
        have := flowsAndSlotSets_aux_bound hd hc T v
        rw [delta]
        simp [FlowScalar.unit,ne.symm]
        omega
      let Q : GridPath p m :=
        ⟨0, ⟨fun _ ↦ v, fun i j _ ↦ Fin.ext (by omega)⟩, Fin.elim0, fun i ↦ Fin.elim0 i⟩
      refine ⟨v,Q,S,hv,rfl,rfl,Subset.rfl,fun _ ↦ by ring,?_,?_,fun _ i ↦ Fin.elim0 i⟩
      · rintro _ ⟨i,rfl⟩
        exact ⟨.inl rfl,empty v zero (by omega)⟩
      intro f
      simp [Q]
    have hv' : flowsAndSlotSets_aux_cut d S v < 0 := by rw [delta]; simp [FlowScalar.unit,ne.symm]; omega
    obtain ⟨t,Q,R,ht,hq,htq,sub,bal,touch,arcs,dir⟩ := flowsAndSlotSets_aux_peel d hd hc S v hv'
    have pos : flowsAndSlotSets_aux_cut d T t > 0 := by
      have nt : t ≠ u := by
        rintro rfl
        exact ht.ne' (sum_eq_zero gu)
      rw [delta] at ht
      simp only [FlowScalar.unit,ite_eq_right nt.symm] at ht
      split_ifs at ht <;> omega
    exact ⟨t,Q,R,pos,hq,htq,sub.1,bal,fun w h ↦
      ⟨.inr (touch w h).1,(touch w h).2⟩,arcs,dir⟩
  obtain ⟨t,Q,R,ht,hq,htq,sub,bal,touch,arcs,dir⟩ := tailPath
  have fresh : u ∉ Set.range Q.vertex := by
    intro h
    rcases (touch u h).1 with h | ⟨f,hf,hne⟩
    · exact ne h.symm
    exact hne (gu f hf)
  obtain ⟨P,hp,lp,vertices,edges,forward⟩ := flowsAndSlotSets_aux_push u e Q fresh (by rw [hq]; exact step)
  refine ⟨t,P,R,ht,hp,lp.trans htq,Finset.ssubset_of_subset_of_ssubset sub (erase_ssubset he),
    fun w ↦ by rw [bal,delta]; ring, ?_, ?_, ?_⟩
  · intro w hw
    rcases (vertices w).mp hw with rfl | h
    · exact ⟨⟨e,he,neg.ne⟩, fun f hf ↦ gu f (sub hf)⟩
    refine ⟨?_, (touch w h).2⟩
    rcases (touch w h).1 with rfl | ⟨f,hf,hne⟩
    · exact ⟨e,he,by omega⟩
    exact ⟨f,(mem_erase.mp hf).2,hne⟩
  · intro f
    have en : e ∉ R := fun h ↦ notMem_erase _ _ (sub h)
    rw [edges,arcs]
    by_cases h : f = e <;> simp [h,S,he,en]
  exact fun nn ↦ forward (by rw [hq]; exact fwd (nn _)) (dir nn)
termination_by T.card
decreasing_by exact card_erase_lt_of_mem he

end

section
variable {p m : ℕ}

private def flowsAndSlotSets_aux_level (p m : ℕ) : Vertex → ℕ
  | .inl k => if k < p then 0 else 2*(p+m)+3
  | .inr (b,r,a) => 2*(p-r+a) + if b then 1 else 0

private theorem flowsAndSlotSets_aux_rank (e : Arc p m) :
    flowsAndSlotSets_aux_level p m (tail e) < flowsAndSlotSets_aux_level p m (head e) ∧
    (∀ k, tail e = .inl k → k < p) ∧
    (∀ k, head e = .inl k → ∃ a < m, k = p+a) := by
  rcases e with ⟨r,a,i⟩
  fin_cases i
  · by_cases h : a.val = 0 <;>
      simp [tail, head, west, h, flowsAndSlotSets_aux_level, show p - 1 - r.val < p by omega]
    omega
  · by_cases h : r.val = 0
    · simp [tail,head,south,h,flowsAndSlotSets_aux_level]
      omega
    simp [tail,head,south,h,flowsAndSlotSets_aux_level]
    omega
  · simp [tail,head,flowsAndSlotSets_aux_level]

private theorem flowsAndSlotSets_aux_decomp (y : Arc p m → ℤ) (hy : Flow y)
    (T : Finset (Arc p m)) (ht : ∀ e ∈ T, y e = 1)
    (cons : ∀ b r a, flowsAndSlotSets_aux_cut y T (.inr (b,r,a)) = 0) :
    ∃ (n : ℕ) (P : Fin n → GridPath p m),
      (Pairwise fun i j ↦ Disjoint (Set.range (P i).vertex) (Set.range (P j).vertex)) ∧
      (∀ i, ∃ s < p, ∃ a < m, (P i).Joins s (p + a)) ∧
      (∀ i k, tail ((P i).arc k) = (P i).vertex k.castSucc ∧
        head ((P i).arc k) = (P i).vertex k.succ) ∧
      (∀ e, e ∈ T ↔ ∃ i, e ∈ Set.range (P i).arc) ∧
      ∀ i w, w ∈ Set.range (P i).vertex → ∃ e ∈ T, flowsAndSlotSets_aux_flux y e w ≠ 0 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨0,Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,
      fun e ↦ by simp,fun i ↦ Fin.elim0 i⟩
  obtain ⟨e,he,lo⟩ := T.exists_min_image (fun f ↦ flowsAndSlotSets_aux_level p m (tail f)) hT
  have ne (f) (hf : f ∈ T) : head f ≠ tail e :=
    fun eq ↦ (lt_irrefl _ ((lo f hf).trans_lt ((flowsAndSlotSets_aux_rank f).1.trans_eq (congrArg _ eq))))
  have neg : flowsAndSlotSets_aux_cut y T (tail e) < 0 := by
    refine sum_neg' (fun f hf ↦ ?_) ⟨e,he,?_⟩
    · simp [flowsAndSlotSets_aux_flux,FlowScalar.inc,FlowScalar.unit,ht f hf,ne f hf]
      split <;> simp
    simp [flowsAndSlotSets_aux_flux,FlowScalar.inc,FlowScalar.unit,ht e he,ne e he]
  obtain ⟨s,hs,start⟩ : ∃ s < p, tail e = Sum.inl s := by
    cases h : tail e with
    | inl s => exact ⟨s,(flowsAndSlotSets_aux_rank e).2.1 s h,rfl⟩
    | inr v =>
      obtain ⟨b,r,a⟩ := v
      rw [h,cons] at neg
      exact (lt_irrefl _ neg).elim
  rw [start] at neg
  obtain ⟨v,Q,R,pos,hq,last,sub,bal,touch,edges,dir⟩ :=
    flowsAndSlotSets_aux_peel y (fun f ↦ ⟨by have := hy.1 f; omega,(hy.1 f).2⟩) hy.2 T _ neg
  obtain ⟨a,ha,rfl⟩ : ∃ a < m, v = Sum.inl (p+a) := by
    rcases v with k | ⟨b,r,a⟩
    · have hit : ∃ f ∈ T, head f = Sum.inl k := by
        by_contra! no
        apply pos.not_ge
        refine sum_nonpos fun f hf ↦ ?_
        simp [flowsAndSlotSets_aux_flux,FlowScalar.inc,FlowScalar.unit,no f hf,ht f hf]
        split <;> simp
      obtain ⟨f,_,hf⟩ := hit
      obtain ⟨a,ha,rfl⟩ := (flowsAndSlotSets_aux_rank f).2.2 k hf
      exact ⟨a,ha,rfl⟩
    rw [cons] at pos
    exact (lt_irrefl _ pos).elim
  obtain ⟨n,P,dis,joins,fwd,cover,use⟩ := flowsAndSlotSets_aux_decomp y hy R (fun f hf ↦ ht f (sub.1 hf))
    (fun b r c ↦ by rw [bal,cons]; simp [FlowScalar.unit])
  have sep (i) : Disjoint (Set.range Q.vertex) (Set.range (P i).vertex) := by
    refine Set.disjoint_left.mpr fun w hw h ↦ ?_
    obtain ⟨f,hf,nz⟩ := use i w h
    exact nz ((touch w hw).2 f hf)
  let A : Fin (n+1) → GridPath p m := Fin.cons Q P
  have aS (i : Fin n) : A i.succ = P i := by simp [A]
  refine ⟨n+1,A,?_,?_,?_,?_,?_⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp at hij ⊢
    · exact sep _
    · exact (sep _).symm
    exact dis hij
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨s,hs,a,ha,hq,last⟩
    | succ i => simpa only [aS] using joins i
  · intro i
    cases i using Fin.cases with
    | zero => exact dir (fun f ↦ (hy.1 f).1)
    | succ i => rw [aS]; exact fwd i
  · intro f
    constructor
    · intro hf
      by_cases h : f ∈ R
      · obtain ⟨i,hi⟩ := (cover f).mp h
        exact ⟨i.succ, by rw [aS]; exact hi⟩
      exact ⟨0, (edges f).mpr ⟨hf,h⟩⟩
    rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact ((edges f).mp hi).1
    | succ i =>
      rw [aS] at hi
      exact sub.1 ((cover f).mpr ⟨i,hi⟩)
  intro i w hw
  cases i using Fin.cases with
  | zero => exact (touch w hw).1
  | succ i =>
    rw [aS] at hw
    obtain ⟨f,hf,g⟩ := use i w hw
    exact ⟨f,sub.1 hf,g⟩
termination_by T.card
decreasing_by exact card_lt_card sub

private theorem flowsAndSlotSets_aux_read {y : Arc p m → ℤ} {J : Finset ℕ} (h : SlotSet p m J)
    (hn : net y = FlowScalar.demand p J) : selected y = J := by
  ext k
  rw [selected, mem_filter, hn, FlowScalar.demand]
  by_cases hk : k ∈ J
  · simp [hk, h.1 hk]
  simp [hk]

private theorem flowsAndSlotSets_aux_demand {y : Arc p m → ℤ} (hy : Flow y) :
    SlotSet p m (selected y) ∧ net y = FlowScalar.demand p (selected y) := by
  obtain ⟨J,hJ,h⟩ := FlowScalar.read_slots (x := y) hy.1 hy.2
  rw [flowsAndSlotSets_aux_read (y := y) hJ h]
  exact ⟨hJ,h⟩

end

/-- Lemma G.4 (Flows and slot sets). Every flow selects p slots and decomposes
into vertex-disjoint directed paths from used entries to used exits. Every
p-set is selected by some flow. -/
theorem flowsAndSlotSets (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (∀ y : Arc p m → ℤ, Flow y → (selected y).card = p ∧ PathDecomposition y) ∧
    (∀ J, SlotSet p m J → ∃ y : Arc p m → ℤ, Flow y ∧ selected y = J) := by
  clear hp hm
  constructor
  · intro y hy
    refine ⟨(flowsAndSlotSets_aux_demand hy).1.2, ?_⟩
    let T := univ.filter fun e ↦ y e = 1
    have ht (e) : e ∈ T ↔ y e = 1 := by simp [T]
    have cons (b r a) : flowsAndSlotSets_aux_cut y T (.inr (b,r,a)) = 0 := by
      rw [← hy.2 b r a]
      change _ = ∑ e, flowsAndSlotSets_aux_flux y e (.inr (b,r,a))
      refine sum_subset (subset_univ _) fun e _ he ↦ ?_
      have := mt (ht e).mpr he
      have := hy.1 e
      simp [flowsAndSlotSets_aux_flux, show y e = 0 by omega]
    obtain ⟨n,P,dis,joins,dir,cover,_⟩ := flowsAndSlotSets_aux_decomp y hy T (fun e ↦ (ht e).mp) cons
    exact ⟨n,P,dis,joins,dir,fun e ↦ (ht e).symm.trans (cover e)⟩
  intro J hJ
  let y : Arc p m → ℤ := FlowScalar.wire (FlowScalar.canonical p J)
  obtain ⟨hb,hn⟩ := (FlowScalar.gridFlows y hJ).mpr ⟨_,FlowScalar.canonical_admissible hJ,rfl⟩
  exact ⟨y,⟨hb,fun b r a ↦ congrFun hn (.inr (b,r,a))⟩,flowsAndSlotSets_aux_read hJ hn⟩

section

variable {p m : ℕ}

/-- Signed unit flow on an undirected path. Its net inflow telescopes. -/
private theorem noAlternatingEnds_aux_signed (Q : GridPath p m) {s t : ℕ}
    (hq : Q.Joins s t) :
    ∃ y : Arc p m → ℝ,
      (∀ v, net y v = (if (Sum.inl t : Vertex) = v then 1 else 0) -
        (if (Sum.inl s : Vertex) = v then 1 else 0)) ∧
      ∀ e, (tail e ∉ Set.range Q.vertex ∨ head e ∉ Set.range Q.vertex) → y e = 0 := by
  let w (i : Fin Q.length) : ℝ := if tail (Q.arc i) = Q.vertex i.castSucc then 1 else -1
  let y (e : Arc p m) := ∑ i, if Q.arc i = e then w i else 0
  refine ⟨y, ?_, ?_⟩
  · intro v
    let f (i : Fin (Q.length+1)) : ℝ := if Q.vertex i = v then 1 else 0
    have step (i : Fin Q.length) :
        ((if head (Q.arc i) = v then (1 : ℝ) else 0) -
         (if tail (Q.arc i) = v then 1 else 0)) * w i = f i.succ - f i.castSucc := by
      have ne : Q.vertex i.succ ≠ Q.vertex i.castSucc :=
        Q.vertex.injective.ne (by simp [Fin.ext_iff])
      rcases Sym2.eq_iff.mp (Q.follows i) with ⟨u,b⟩ | ⟨u,b⟩ <;> simp [w, f, u, b, ne]
    have tel := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
    have goal : net y v = ∑ i : Fin Q.length, (f i.succ - f i.castSucc) := by
      unfold net y
      simp only [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ by simpa using step i
    rw [goal, sum_sub_distrib, ← hq.1, ← hq.2]
    change _ = f (Fin.last _) - f 0
    linarith only [tel]
  intro e h
  refine sum_eq_zero fun i _ ↦ ite_eq_right ?_
  rintro rfl
  rcases Sym2.eq_iff.mp (Q.follows i) with ⟨u,b⟩ | ⟨u,b⟩ <;>
    exact h.elim (fun g ↦ g ⟨_, u.symm⟩) (fun g ↦ g ⟨_, b.symm⟩)

private def noAlternatingEnds_aux_value (p : ℕ) (Y : ℕ × ℕ → ℝ) : Vertex → ℝ
  | .inl s => Y (boundaryCorner p (s+1))
  | .inr (_,r,a) => Y (r,a)

/-- At either end off the first path, the incident corner differences vanish. -/
private theorem noAlternatingEnds_aux_edge (Y : ℕ × ℕ → ℝ) (e : Arc p m)
    (off : ∀ f : Arc p m, tail f = tail e ∨ head f = head e → differences Y f = 0) :
    noAlternatingEnds_aux_value p Y (tail e) = noAlternatingEnds_aux_value p Y (head e) := by
  rcases e with ⟨r,a,i⟩
  fin_cases i
  · change noAlternatingEnds_aux_value p Y (west p r.val a.val) = Y (r.val,a.val)
    by_cases ha : a.val = 0
    · rw [west, ite_eq_left ha, noAlternatingEnds_aux_value, boundaryCorner,
        show p - (p-1-r.val+1) = r.val by omega, show p-1-r.val+1-p = 0 by omega, ha]
    let b : Fin m := ⟨a.val-1, by omega⟩
    have u := off (r,b,1) (.inl (by change Sum.inr _ = west _ _ _; rw [west, ite_eq_right ha]))
    change Y (r.val,b.val) - Y (r.val,b.val+1) = 0 at u
    rw [show b.val+1 = a.val by dsimp [b]; omega] at u
    rw [west, ite_eq_right ha]
    exact sub_eq_zero.mp u
  · change Y (r.val,a.val) = noAlternatingEnds_aux_value p Y (south p r.val a.val)
    by_cases hr : r.val = 0
    · have u := off (r,a,1) (.inl rfl)
      change Y (r.val,a.val) - Y (r.val,a.val+1) = 0 at u
      rw [south, ite_eq_left hr, noAlternatingEnds_aux_value, boundaryCorner,
        show p - (p+a.val+1) = 0 by omega, show p+a.val+1-p = a.val+1 by omega]
      rw [hr] at u ⊢
      exact sub_eq_zero.mp u
    let b : Fin p := ⟨r.val-1, by omega⟩
    have u := off (b,a,0) (.inr (by change Sum.inr _ = south _ _ _; rw [south, ite_eq_right hr]))
    change Y (b.val,a.val) - Y (b.val+1,a.val) = 0 at u
    rw [show b.val+1 = r.val by dsimp [b]; omega] at u
    rw [south, ite_eq_right hr]
    exact (sub_eq_zero.mp u).symm
  · rfl

private theorem noAlternatingEnds_aux_boundary (hp : 1 ≤ p) (hm : 1 ≤ m)
    (y : Arc p m → ℝ) (hy : Circulation y) (Y : ℕ × ℕ → ℝ)
    (hY : Normalized p m Y) (eq : differences Y = y) {s t : ℕ}
    (hn : ∀ v, net y v = (if (Sum.inl t : Vertex) = v then 1 else 0) -
      (if (Sum.inl s : Vertex) = v then 1 else 0)) (k : ℕ) (hk : k ≤ p+m) :
    Y (boundaryCorner p k) = (if s < k then 1 else 0) - (if t < k then 1 else 0) := by
  obtain ⟨start, _, left, right⟩ := planarBoundaryValues p m hp hm y hy Y hY eq
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have step : Y (boundaryCorner p (k+1)) - Y (boundaryCorner p k) = -net y (.inl k) := by
      by_cases h : k < p
      · rw [cornerValues_aux_net_west _ _ h, neg_neg]
        have he := left ⟨k,h⟩
        rw [show p-1-k = (⟨k,h⟩ : Fin p).rev.val by simp [Fin.val_rev]; omega]
        exact he.trans (cornerValues_aux_line_at y (⟨k,h⟩ : Fin p).rev ⟨0,hm⟩ 0).symm
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      have ha : a < m := by omega
      rw [cornerValues_aux_net_south]
      exact (right ⟨a,ha⟩).trans (congrArg Neg.neg (cornerValues_aux_line_at y ⟨0,hp⟩ ⟨a,ha⟩ 1).symm)
    rw [hn, ih (by omega)] at step
    simp only [Sum.inl.injEq] at step
    split_ifs at * <;> first | omega | linarith

end

/-- Lemma G.5 (No alternating ends). The ends of two vertex-disjoint paths in
the underlying undirected grid cannot alternate in slot order. -/
theorem noAlternatingEnds (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (Q Q' : GridPath p m) (s₁ s₂ s₃ s₄ : Fin (p + m))
    (hQ : Q.Joins s₁ s₂) (hQ' : Q'.Joins s₃ s₄)
    (hd : Disjoint (Set.range Q.vertex) (Set.range Q'.vertex))
    (h₁₂ : s₁ < s₂) (h₃₄ : s₃ < s₄) :
    ¬ (s₁ < s₃ ∧ s₃ < s₂ ∧ s₂ < s₄) ∧ ¬ (s₃ < s₁ ∧ s₁ < s₄ ∧ s₄ < s₂) := by
  obtain ⟨y, hn, off⟩ := noAlternatingEnds_aux_signed Q hQ
  have hy : Circulation y := by intro b r a; simp [hn]
  obtain ⟨Y, hY, eq⟩ := (cornerValues p m hp hm).1.2.2 hy
  have bd := noAlternatingEnds_aux_boundary hp hm y hy Y hY eq hn
  let g := noAlternatingEnds_aux_value p Y
  have step (i : Fin Q'.length) : g (Q'.vertex i.castSucc) = g (Q'.vertex i.succ) := by
    have dis (j) : Q'.vertex j ∉ Set.range Q.vertex :=
      fun h ↦ Set.disjoint_left.mp hd h ⟨j,rfl⟩
    have e : g (tail (Q'.arc i)) = g (head (Q'.arc i)) := by
      apply noAlternatingEnds_aux_edge
      intro f hf
      rw [eq]
      apply off
      rcases Sym2.eq_iff.mp (Q'.follows i) with ⟨u,b⟩ | ⟨u,b⟩ <;>
        exact hf.imp (fun h ↦ by rw [h,u]; apply dis) (fun h ↦ by rw [h,b]; apply dis)
    rcases Sym2.eq_iff.mp (Q'.follows i) with ⟨u,b⟩ | ⟨u,b⟩ <;> rw [u,b] at e
    · exact e
    exact e.symm
  have same (i : Fin (Q'.length+1)) : g (Q'.vertex 0) = g (Q'.vertex i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (step i)
  have endp := same (Fin.last _)
  rw [hQ'.1, hQ'.2] at endp
  change Y (boundaryCorner p (s₃.val+1)) = Y (boundaryCorner p (s₄.val+1)) at endp
  rw [bd _ s₃.isLt, bd _ s₄.isLt] at endp
  constructor <;> rintro ⟨u,v,w⟩ <;> split_ifs at endp <;> first | omega | norm_num at endp

section

variable {p m : ℕ}

private def leastFlowCostsSatisfyIdentity_aux_cost (γ : Arc p m → ℝ) (x : Arc p m → ℤ) : ℝ :=
  ∑ e, γ e * (x e : ℝ)

private theorem leastFlowCostsSatisfyIdentity_aux_best (hp : 1 ≤ p) (hm : 1 ≤ m) (γ : Arc p m → ℝ)
    {S : Finset ℕ} (h : SlotSet p m S) :
    (∃ x, Flow x ∧ selected x = S ∧ leastFlowCost γ S = leastFlowCostsSatisfyIdentity_aux_cost γ x) ∧
    ∀ x, (∀ e, 0 ≤ x e ∧ x e ≤ (1 : ℤ)) → net x = FlowScalar.demand p S →
      leastFlowCost γ S ≤ leastFlowCostsSatisfyIdentity_aux_cost γ x := by
  let L := {x : Arc p m → ℤ | Flow x ∧ selected x = S}
  have fin : L.Finite :=
    (Set.Finite.pi fun _ : Arc p m ↦ Set.finite_Icc (0 : ℤ) 1).subset
      fun _ hx i _ ↦ hx.1.1 i
  obtain ⟨x,hx,hmin⟩ := Set.exists_min_image L (leastFlowCostsSatisfyIdentity_aux_cost γ) fin
    ((flowsAndSlotSets p m hp hm).2 S h)
  have eq : leastFlowCost γ S = leastFlowCostsSatisfyIdentity_aux_cost γ x := by
    apply IsLeast.csInf_eq
    refine ⟨⟨x,hx.1,hx.2,rfl⟩, ?_⟩
    rintro c ⟨y,hy,hs,rfl⟩
    exact hmin y ⟨hy,hs⟩
  refine ⟨⟨x,hx.1,hx.2,eq⟩, ?_⟩
  intro y hy hn
  rw [eq]
  exact hmin y ⟨⟨hy,fun b r a ↦ congrFun hn (.inr (b,r,a))⟩,flowsAndSlotSets_aux_read h hn⟩

private theorem leastFlowCostsSatisfyIdentity_aux_pair (p : ℕ) {X : Finset ℕ} {a b : ℕ}
    (ne : a ≠ b) (ha : a ∉ X) (hb : b ∉ X) (v : Vertex) :
    FlowScalar.demand p (insert a (insert b X)) v = FlowScalar.demand p X v +
      FlowScalar.unit (.inl a) v + FlowScalar.unit (.inl b) v := by
  rcases v with k | v
  · by_cases h : a = k
    · subst k
      simp [FlowScalar.demand,FlowScalar.unit,ha,ne.symm]
      omega
    by_cases g : b = k
    · subst k
      simp [FlowScalar.demand,FlowScalar.unit,hb,ne]
      omega
    simp [FlowScalar.demand, FlowScalar.unit, h, g, Ne.symm h, Ne.symm g]
  simp [FlowScalar.demand,FlowScalar.unit]

private theorem leastFlowCostsSatisfyIdentity_aux_reverse (Q : GridPath p m) {s t : ℕ} (h : Q.Joins s t) :
    ∃ P : GridPath p m, P.Joins t s ∧ Set.range P.vertex ⊆ Set.range Q.vertex := by
  let v := Fin.revPerm.toEmbedding.trans Q.vertex
  let f (i : Fin Q.length) := Q.arc i.rev
  have follows (i : Fin Q.length) : s(tail (f i),head (f i)) = s(v i.castSucc,v i.succ) := by
    change s(tail (Q.arc i.rev),head (Q.arc i.rev)) =
      s(Q.vertex i.castSucc.rev,Q.vertex i.succ.rev)
    rw [Q.follows,Fin.rev_castSucc,Fin.rev_succ,Sym2.eq_swap]
  refine ⟨⟨_,v,f,follows⟩,⟨?_,?_⟩,?_⟩
  · change Q.vertex (Fin.rev 0) = _
    rw [Fin.rev_zero,h.2]
  · change Q.vertex (Fin.rev (Fin.last _)) = _
    rw [Fin.rev_last,h.1]
  rintro _ ⟨i,rfl⟩
  exact ⟨i.rev,rfl⟩

end

section
variable {p m : ℕ}

-- Swap the flows along the extracted path, whose arcs form the complement of R.
private theorem leastFlowCostsSatisfyIdentity_aux_swap (hp : 1 ≤ p) (hm : 1 ≤ m) (γ : Arc p m → ℝ)
    {x y : Arc p m → ℤ} (hx : Flow x) (hy : Flow y)
    {U V : Finset ℕ} (hu : SlotSet p m U) (hv : SlotSet p m V)
    (R : Finset (Arc p m))
    (hu' : ∀ w, net y w + flowsAndSlotSets_aux_cut (x-y) R w = FlowScalar.demand p U w)
    (hv' : ∀ w, net x w - flowsAndSlotSets_aux_cut (x-y) R w = FlowScalar.demand p V w) :
    leastFlowCost γ U + leastFlowCost γ V ≤
      leastFlowCostsSatisfyIdentity_aux_cost γ y + leastFlowCostsSatisfyIdentity_aux_cost γ x := by
  let z (e) := if e ∈ R then (x-y) e else 0
  have nz (w) : net z w = flowsAndSlotSets_aux_cut (x-y) R w := by
    change (∑ e, FlowScalar.inc tail head e w * z e) = _
    simp [flowsAndSlotSets_aux_cut,flowsAndSlotSets_aux_flux,z,mul_ite]
  have left : net (y+z) = FlowScalar.demand p U := by
    funext w
    rw [← hu',← nz]
    simp [net,mul_add,sum_add_distrib]
  have right : net (x-z) = FlowScalar.demand p V := by
    funext w
    rw [← hv',← nz]
    simp [net,mul_sub,sum_sub_distrib]
  have h₁ := (leastFlowCostsSatisfyIdentity_aux_best hp hm γ hu).2 (y+z) (by
    intro e
    have := hx.1 e
    have := hy.1 e
    simp only [Pi.add_apply,z,Pi.sub_apply]
    split <;> omega) left
  have h₂ := (leastFlowCostsSatisfyIdentity_aux_best hp hm γ hv).2 (x-z) (by
    intro e
    have := hx.1 e
    have := hy.1 e
    simp only [Pi.sub_apply,z]
    split <;> omega) right
  refine (add_le_add h₁ h₂).trans_eq ?_
  simp only [leastFlowCostsSatisfyIdentity_aux_cost,← sum_add_distrib,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem leastFlowCostsSatisfyIdentity_aux_exchange (hp : 1 ≤ p) (hm : 1 ≤ m) (γ : Arc p m → ℝ)
    {X : Finset ℕ} {s t u v : ℕ}
    (ns : s ∉ X) (nt : t ∉ X) (nu : u ∉ X) (nv : v ∉ X)
    (st : s ≠ t) (su : s ≠ u) (sv : s ≠ v) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (hst : SlotSet p m (insert s (insert t X))) (huv : SlotSet p m (insert u (insert v X)))
    (hsu : SlotSet p m (insert s (insert u X))) (htv : SlotSet p m (insert t (insert v X)))
    (hsv : SlotSet p m (insert s (insert v X))) (htu : SlotSet p m (insert t (insert u X))) :
    let F := pairValue (leastFlowCost γ) X
    ((∃ Q P : GridPath p m, Q.Joins s u ∧ P.Joins t v ∧
        Disjoint (Set.range Q.vertex) (Set.range P.vertex)) ∧
      F s v + F t u ≤ F s t + F u v) ∨
    F s u + F t v ≤ F s t + F u v := by
  obtain ⟨x,hx,ex,px⟩ := (leastFlowCostsSatisfyIdentity_aux_best hp hm γ huv).1
  obtain ⟨y,hy,ey,py⟩ := (leastFlowCostsSatisfyIdentity_aux_best hp hm γ hst).1
  have nx := (flowsAndSlotSets_aux_demand hx).2
  have ny := (flowsAndSlotSets_aux_demand hy).2
  rw [ex] at nx
  rw [ey] at ny
  let d := x-y
  have hd (e) : -1 ≤ d e ∧ d e ≤ 1 := by
    have := hx.1 e
    have := hy.1 e
    change -1 ≤ x e - y e ∧ x e - y e ≤ 1
    omega
  have total (w) : flowsAndSlotSets_aux_cut d univ w = net x w - net y w := by
    change net (x-y) w = _
    simp [net,mul_sub,sum_sub_distrib]
  have hc : Circulation d := by
    intro b r a
    exact (total _).trans (by rw [hx.2,hy.2,sub_zero])
  let I (k : ℕ) := FlowScalar.unit (Sum.inl k : Vertex)
  have bal (w) : flowsAndSlotSets_aux_cut d univ w = I u w + I v w - I s w - I t w := by
    rw [total,nx,ny, leastFlowCostsSatisfyIdentity_aux_pair p st ns nt,
        leastFlowCostsSatisfyIdentity_aux_pair p uv nu nv]
    unfold I
    ring
  have source : flowsAndSlotSets_aux_cut d univ (.inl s) < 0 := by
    simp [bal,I,FlowScalar.unit,st.symm,su.symm,sv.symm]
  obtain ⟨b,Q,R,hb,start,stop,_,rest,touch,_,_⟩ :=
    flowsAndSlotSets_aux_peel d hd hc univ _ source
  have dest : b = .inl u ∨ b = .inl v := by
    by_contra! no
    rw [bal] at hb
    simp only [I,FlowScalar.unit,ite_eq_right no.1.symm,ite_eq_right no.2.symm] at hb
    split_ifs at hb <;> omega
  dsimp only [pairValue]
  rw [px,py]
  rcases dest with rfl | rfl
  · have rem (w) : flowsAndSlotSets_aux_cut d R w = I v w - I t w := by
      rw [rest,bal]
      unfold I
      ring
    have source' : flowsAndSlotSets_aux_cut d R (.inl t) < 0 := by
      simp [rem,I,FlowScalar.unit,tv.symm]
    obtain ⟨a,P,R',ha,start',stop',_,_,touch',_,_⟩ :=
      flowsAndSlotSets_aux_peel d hd hc R _ source'
    have target : a = .inl v := by
      by_contra no
      rw [rem] at ha
      simp only [I,FlowScalar.unit,ite_eq_right (Ne.symm no)] at ha
      split_ifs at ha <;> omega
    have dis : Disjoint (Set.range Q.vertex) (Set.range P.vertex) := by
      refine Set.disjoint_left.mpr fun w hw hw' ↦ ?_
      obtain ⟨e,he,ne⟩ := (touch' w hw').1
      exact ne ((touch w hw).2 e he)
    refine .inl ⟨⟨Q,P,⟨start,stop⟩,⟨start',stop'.trans target⟩,dis⟩,
      leastFlowCostsSatisfyIdentity_aux_swap hp hm γ hx hy hsv htu R ?_ ?_⟩
    · intro w
      rw [ny, leastFlowCostsSatisfyIdentity_aux_pair p st ns nt,
          leastFlowCostsSatisfyIdentity_aux_pair p sv ns nv,rem]
      unfold I
      ring
    intro w
    rw [nx, leastFlowCostsSatisfyIdentity_aux_pair p uv nu nv,
        leastFlowCostsSatisfyIdentity_aux_pair p tu nt nu,rem]
    unfold I
    ring
  · have rem (w) : flowsAndSlotSets_aux_cut d R w = I u w - I t w := by
      rw [rest,bal]
      unfold I
      ring
    refine .inr (leastFlowCostsSatisfyIdentity_aux_swap hp hm γ hx hy hsu htv R ?_ ?_)
    · intro w
      rw [ny, leastFlowCostsSatisfyIdentity_aux_pair p st ns nt,
          leastFlowCostsSatisfyIdentity_aux_pair p su ns nu,rem]
      unfold I
      ring
    intro w
    rw [nx, leastFlowCostsSatisfyIdentity_aux_pair p uv nu nv,
        leastFlowCostsSatisfyIdentity_aux_pair p tv nt nv,rem]
    unfold I
    ring

end

/-- Lemma G.6 (Least flow costs satisfy the identity). For arbitrary real arc
costs γ, the least costs f̄′ satisfy the four-point identity (G.2). -/
theorem leastFlowCostsSatisfyIdentity (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (γ : Arc p m → ℝ) : FourPoint p m (leastFlowCost γ) := by
  intro X a b c d h
  have q := fourPointIdentity_aux_quad h
  have ab := q.ab
  have bc := q.bc
  have cd := q.cd
  have ac := ab.trans bc
  have ad := ac.trans cd
  have bd := bc.trans cd
  have stop := q.stop
  have impossible (Q P : GridPath p m) (hq : Q.Joins a c) (hp' : P.Joins b d)
      (dis : Disjoint (Set.range Q.vertex) (Set.range P.vertex)) : False :=
    (noAlternatingEnds p m hp hm Q P ⟨a,ad.trans stop⟩ ⟨c,cd.trans stop⟩
      ⟨b,bd.trans stop⟩ ⟨d,stop⟩ hq hp' dis ac bd).1 ⟨ab,bc,cd⟩
  have rev {i j} (hij : SlotSet p m (insert i (insert j X))) :
      SlotSet p m (insert j (insert i X)) := by rwa [insert_comm]
  let F := pairValue (leastFlowCost γ) X
  have comm (i j) : F i j = F j i := by unfold F pairValue; rw [insert_comm]
  refine le_antisymm (le_min ?_ ?_) ?_
  · rcases leastFlowCostsSatisfyIdentity_aux_exchange hp hm γ q.na q.nb q.nc q.nd ab.ne ac.ne ad.ne bc.ne bd.ne cd.ne
        q.left q.right q.ac q.bd q.ad q.mid with ⟨⟨Q,P,u,v,dis⟩,_⟩ | le
    · exact (impossible Q P u v dis).elim
    exact le
  · rcases leastFlowCostsSatisfyIdentity_aux_exchange hp hm γ q.na q.nd q.nc q.nb ad.ne ac.ne ab.ne cd.ne' bd.ne' bc.ne'
        q.ad (rev q.mid) q.ac (rev q.bd) q.left (rev q.right) with ⟨⟨Q,P,u,v,dis⟩,_⟩ | le
    · obtain ⟨P',v',sub⟩ := leastFlowCostsSatisfyIdentity_aux_reverse P v
      exact (impossible Q P' u v' (dis.mono_right sub)).elim
    change F a c + F d b ≤ F a d + F c b at le
    rw [comm d b,comm c b] at le
    exact le
  · rcases leastFlowCostsSatisfyIdentity_aux_exchange hp hm γ q.na q.nc q.nb q.nd ac.ne ab.ne ad.ne bc.ne' cd.ne bd.ne
        q.ac q.bd q.left q.right q.ad (rev q.mid) with ⟨_,le⟩ | le
    · change F a d + F c b ≤ F a c + F b d at le
      rw [comm c b] at le
      exact min_le_of_right_le le
    exact min_le_of_left_le le

open Shared in
/-- Lemma G.7 (Staircase sets have one flow). Exactly one flow selects J(A,B).
Its arcs of value one are the paths Qₛ with bends at (p − B + s, A − s + 1)
for s from 1 to min(A,B). -/
theorem staircaseSetsHaveOneFlow (p m : ℕ) (_hp : 1 ≤ p) (_hm : 1 ≤ m)
    (A B : ℕ) (hA : A ≤ m) (hB : B ≤ p) :
    ∃ y : Arc p m → ℤ, (Flow y ∧ selected y = staircase p A B) ∧
      (∀ y' : Arc p m → ℤ, Flow y' ∧ selected y' = staircase p A B → y' = y) ∧
      ∀ e, y e = 1 ↔ ∃ s, 1 ≤ s ∧ s ≤ min A B ∧ OnStaircasePath A B s e := by
  have read {y : Arc p m → ℤ} {S : Finset ℕ} (hS : FlowScalar.Slots p m S)
      (hn : FlowScalar.net FlowScalar.tail FlowScalar.head y = FlowScalar.demand p S) :
      selected y = S := by
    change (range (p + m)).filter (fun s ↦
      FlowScalar.net FlowScalar.tail FlowScalar.head y (.inl s) +
        (if s < p then 1 else 0) = 1) = S
    ext s
    rw [mem_filter, hn, FlowScalar.demand]
    by_cases h : s ∈ S
    · simp [h, hS.1 h]
    · simp [h]
  have hJ := FlowScalar.rect_slots hB hA
  have hH := FlowScalar.canonical_admissible hJ
  let H := FlowScalar.canonical p (FlowScalar.rect p B A)
  let y : Arc p m → ℤ := FlowScalar.wire H
  obtain ⟨hy, hn⟩ := (FlowScalar.gridFlows y hJ).mpr ⟨_, hH, rfl⟩
  refine ⟨y, ⟨⟨hy, ?_⟩, read hJ hn⟩, ?_, ?_⟩
  · intro b r a
    exact congrFun hn (.inr (b, r, a))
  · rintro y' ⟨⟨hb, hc⟩, hsel⟩
    obtain ⟨S, hS, he⟩ := FlowScalar.read_slots (x := y') hb hc
    have e : S = FlowScalar.rect p B A := (read hS he).symm.trans hsel
    subst S
    obtain ⟨K, hK, rfl⟩ := (FlowScalar.gridFlows y' hJ).mp ⟨hb, he⟩
    have eq : K = H := by
      funext r a
      exact (FlowScalar.rect_height hB hA hK r a).trans (FlowScalar.rect_height hB hA hH r a).symm
    rw [eq]
  · rintro ⟨r, a, k⟩
    constructor
    · intro he
      refine ⟨min (B - r.val) (A - a.val), ?_⟩
      fin_cases k <;>
        simp [y, H, FlowScalar.wire, FlowScalar.rect_height hB hA hH, OnStaircasePath] at he ⊢ <;>
        omega
    · rintro ⟨s, hs, ht, he⟩
      fin_cases k <;>
        simp [y, H, FlowScalar.wire, FlowScalar.rect_height hB hA hH, OnStaircasePath] at he ⊢ <;>
        omega

private theorem leastFlowCostsAreTableValues_aux_trim {n m : ℕ} (h : n ≤ m) (f : ℕ → ℤ) :
    (∑ j ∈ range m, if j < n then f j else 0) = ∑ j ∈ range n, f j := by
  have e : (range m).filter (· < n) = range n := by ext; simp; omega
  rw [← sum_filter,e]

/-- The eastward part of each path telescopes to its bend price. Summing
those prices from the last path to the first gives the staircase value. -/
private theorem leastFlowCostsAreTableValues_aux_price (T : Table) {A B : ℕ}
    (hA : A ≤ T.m) (hB : B ≤ T.p) {y : Arc T.p T.m → ℤ} (hy : Flow y)
    (paths : ∀ e, y e = 1 ↔ ∃ s, 1 ≤ s ∧ s ≤ min A B ∧ OnStaircasePath A B s e) :
    ∑ e, T.cost e * y e = T.fbar (staircase T.p A B) := by
  let V (r j) := T.fbar (staircase T.p j r)
  let W (r j) := V (r+1) j - V r (j-1)
  let k (r) := A - (B-r)
  let D (r) := V r (k r)
  have zero (r) : V r 0 = 0 := by
    have eq : staircase T.p 0 r = range T.p := by ext i; simp [staircase]; omega
    simp [V,eq,Table.fbar]
  have w0 (r) : W r 0 = 0 := by simp [W,zero]
  have price (r : Fin T.p) (a : Fin T.m) :
      T.cost (r,a,0) = W r.val (a.val+1) - W r.val a.val := by
    have e (j : ℕ) : T.varpi (T.p - r.val) j = W r.val j := by
      unfold Table.varpi
      rw [show T.p - (T.p - r.val) = r.val by omega]
    by_cases h : a.val = 0 <;> simp [Table.cost,h,e,w0]
  have westArc (r : Fin T.p) (a : Fin T.m) :
      y (r,a,0) = if r.val < B ∧ a.val < k (r.val+1) then 1 else 0 := by
    have bit := hy.1 (r,a,0)
    have iff := paths (r,a,0)
    simp only [OnStaircasePath] at iff
    unfold k
    split
    · apply iff.mpr
      refine ⟨B-r.val, ?_, ?_, .inl ⟨?_, ?_, by decide⟩⟩ <;> omega
    · have ne : y (r,a,0) ≠ 1 := by
        intro h
        obtain ⟨s,hs,le,g⟩ := iff.mp h
        rcases g with ⟨_,_,_⟩ | ⟨_,_,bad⟩
        · omega
        exact bad rfl
      omega
  have row (r : Fin T.p) :
      (∑ a : Fin T.m, T.cost (r,a,0) * y (r,a,0)) =
        if r.val < B then D (r.val+1) - D r.val else 0 := by
    by_cases hr : r.val < B
    · simp only [price,westArc,hr,true_and,↓reduceIte,mul_ite,mul_one,mul_zero]
      rw [Fin.sum_univ_eq_sum_range (fun a ↦
        if a < k (r.val+1) then W r.val (a+1) - W r.val a else 0)]
      have hk : k (r.val+1) ≤ T.m := (Nat.sub_le _ _).trans hA
      rw [leastFlowCostsAreTableValues_aux_trim hk, sum_range_sub (W r.val), w0, sub_zero]
      unfold W D
      rw [show k (r.val+1) - 1 = k r.val by unfold k; omega]
    simp [westArc,hr]
  have sum : (∑ e, T.cost e * y e) =
      ∑ r : Fin T.p, ∑ a : Fin T.m, T.cost (r,a,0) * y (r,a,0) := by
    simp [Fintype.sum_prod_type,Table.cost]
  rw [sum]
  simp_rw [row]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r < B then D (r+1) - D r else 0),
    leastFlowCostsAreTableValues_aux_trim hB, sum_range_sub D]
  have d0 : D 0 = 0 := by simp [D,V,staircase,Table.fbar]
  rw [d0,sub_zero]
  simp [D,V,k]

/-- Lemma G.8 (The least flow costs are the table values). With the prices
from ϖ, the least cost of selecting any p-set J equals f(ξ(J)) − f₀. -/
theorem leastFlowCostsAreTableValues (T : Table) (hp : 1 ≤ T.p) (hm : 1 ≤ T.m) :
    ∀ J, SlotSet T.p T.m J → leastFlowCost (fun e ↦ (T.cost e : ℝ)) J = T.fbar J := by
  let γ := fun e ↦ (T.cost e : ℝ)
  have real : FourPoint T.p T.m (fun J ↦ (T.fbar J : ℝ)) := by
    intro X a b c d h
    have eq := fourPointIdentity T (by have := h.count; omega) X a b c d h
    dsimp only [pairValue] at eq ⊢
    exact_mod_cast eq
  refine staircaseSetsDetermineArray T.p T.m (leastFlowCost γ) _
    (leastFlowCostsSatisfyIdentity T.p T.m hp hm γ) real ?_
  intro A hA B hB
  obtain ⟨y,hy,uniq,paths⟩ := staircaseSetsHaveOneFlow T.p T.m hp hm A B hA hB
  obtain ⟨x,hx,hs,eq⟩ :=
    (leastFlowCostsSatisfyIdentity_aux_best hp hm γ (FlowScalar.rect_slots hB hA)).1
  rw [uniq x ⟨hx,hs⟩] at eq
  refine eq.trans ?_
  unfold leastFlowCostsSatisfyIdentity_aux_cost γ
  exact_mod_cast leastFlowCostsAreTableValues_aux_price T hA hB hy.1 paths

end GroupOptimization.DeltaModularIP
