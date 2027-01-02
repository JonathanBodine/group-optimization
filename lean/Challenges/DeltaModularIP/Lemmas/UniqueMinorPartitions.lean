import Challenges.DeltaModularIP.Shared.StrandCuts

/-!
# Unique minor partitions (Appendix D.9–D.16)

Rows and columns can have arbitrary labels. The input and output borders are indexed by
finite types S and T of sizes s and r. All matrices and linear forms are binary.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical

namespace UniqueMinor

variable {E R C S T I J K : Type} {n m d p q t N : ℕ}

/-- Definition D.29 (Admissible data). Store A⁰ and the jump J = A⁰ + A¹, so that
the later reading A¹ is A⁰ + J. The sets R and C need not be finite. -/
structure Data (R C S T : Type) where
  A₀ : Matrix R C (ZMod 2)
  jump : Matrix R C (ZMod 2)
  YIn : Matrix R S (ZMod 2)
  YOut : Matrix T C (ZMod 2)

/-- Definition D.29 (Admissible data). Use A¹ when the row occurs later than the column. -/
def Data.A₁ (P : Data R C S T) := P.A₀ + P.jump

/-- Definition D.29 (Admissible data). The array has one index per occurrence. Only comparisons
of row and column times matter. Integer ranks suffice for distinct real times. Ties in the
ranks are resolved by placing columns first and ordering each kind arbitrarily, which gives a
list with distinct times and the same array. -/
def Data.array (P : Data R C S T) (i : I → R) (j : J → C) (x : I → ℤ) (y : J → ℤ) :
    ChartData I J S T :=
  ⟨Matrix.of fun a b ↦ if y b ≤ x a then P.A₁ (i a) (j b) else P.A₀ (i a) (j b),
    P.YIn.submatrix i id, P.YOut.submatrix id j⟩

/-- Definition D.29 (Admissible data). Every finite occurrence array satisfies the
nonzero response condition. `AdmissibleData` adds the two border size bounds. -/
def Admissible (P : Data R C S T) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (i : I → R) (j : J → C) (x : I → ℤ) (y : J → ℤ),
    NonzeroResponses (P.array i j x y)

/-- Definition D.29 (Admissible data). Each border has size at most h, independently of
the number of occurrences. Together with `Admissible` this makes every array a bordered chart. -/
def AdmissibleData [Fintype S] [Fintype T] (h : ℕ) (P : Data R C S T) : Prop :=
  Fintype.card S ≤ h ∧ Fintype.card T ≤ h ∧ Admissible P

/-- Definition D.29 (Admissible data). Each column of Ψₙ marks the two sites of a tie. -/
def Ψ (n : ℕ) : Matrix (Fin n) (Fin (n - 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0

/-- Definition D.29 (Admissible data). Number the n sites and n − 1 ties from zero. -/
abbrev PathData (n : ℕ) (S T : Type) := Data (Fin n) (Fin (n - 1)) S T

/-- Definition D.29 (Admissible data). An admissible path has jump matrix Ψₙ. -/
def AdmissiblePath [Fintype S] [Fintype T] (h : ℕ) (P : PathData n S T) : Prop :=
  AdmissibleData h P ∧ P.jump = Ψ n

/-- Section D.10 (Forbidden systems). Restrict to the finite sets R₀ and C₀ of rows and columns
in a system. -/
def Data.restrict (P : Data R C S T) (R₀ : Finset R) (C₀ : Finset C) : Data R₀ C₀ S T :=
  ⟨P.A₀.submatrix Subtype.val Subtype.val, P.jump.submatrix Subtype.val Subtype.val,
    P.YIn.submatrix Subtype.val id, P.YOut.submatrix id Subtype.val⟩

section Systems

variable [Fintype R] [Fintype T]

/-- Section D.10 (Forbidden systems). An increment at index u belongs to level u + 1. -/
abbrev Increments (m : ℕ) (R : Type) := Fin m → R → ZMod 2

/-- Section D.10 (Forbidden systems). Totals x are sums over all levels. -/
def totals (ξ : Increments m R) := ∑ u, ξ u

/-- Section D.10 (Forbidden systems). Reading ρ of column c at level l. The indices u < l correspond
to increments at levels at most l. -/
def ρ (P : Data R C S T) (ξ : Increments m R) (z : T → ZMod 2) (c : C) (l : Fin (m + 1)) :=
  (z ᵥ* P.YOut) c + ∑ i,
    ((P.A₀ i c * ∑ u : Fin m, (if l.val ≤ u.val then ξ u i else 0)) +
     (P.A₁ i c * ∑ u : Fin m, (if u.val < l.val then ξ u i else 0)))

/-- Lemma D.30 (Forbidden systems). An equation sets an increment or a reading to zero. -/
abbrev Equation (m : ℕ) (R C : Type) := (R × Fin m) ⊕ (C × Fin (m + 1))

/-- Lemma D.30 (Forbidden systems). All the selected equations hold at the given parameter z. -/
def Solves (P : Data R C S T) (𝒮 : Finset (Equation m R C)) (z : T → ZMod 2)
    (ξ : Increments m R) : Prop :=
  ∀ e ∈ 𝒮, Sum.elim (fun a ↦ ξ a.2 a.1) (fun b ↦ ρ P ξ z b.1 b.2) e = 0

/-- Section D.10 (Forbidden systems). A family of bottom ends pᵢ is a linear map of (x,z). -/
abbrev BottomEnds (R T : Type) := ((R → ZMod 2) × (T → ZMod 2)) →ₗ[ZMod 2] (R → ZMod 2)

/-- Equation (D.2) (Reading in potentials). Add increments through level l to the bottom ends. -/
def φ (p : BottomEnds R T) (ξ : Increments m R) (z : T → ZMod 2) (l : Fin (m + 1)) :=
  p (totals ξ, z) + ∑ u : Fin m, if u.val < l.val then ξ u else 0

/-- Equation (D.2) (Reading in potentials). The fixed term ϑ for the chosen bottom ends. -/
def ϑ (P : Data R C S T) (p : BottomEnds R T) (x : R → ZMod 2) (z : T → ZMod 2) :=
  z ᵥ* P.YOut + x ᵥ* P.A₀ + p (x, z) ᵥ* P.jump

/-- Section D.10 (Forbidden systems). One step imposes vertical copies (left) and zero readings
(right) at the new level, in either direction. -/
def StepEquations (P : Data R C S T) (p : BottomEnds R T) (E : Finset (R ⊕ C))
    (x : R → ZMod 2) (z : T → ZMod 2) (old new : R → ZMod 2) : Prop :=
  ∀ e ∈ E, Sum.elim (fun i ↦ new i = old i) (fun c ↦ ϑ P p x z c + (new ᵥ* P.jump) c = 0) e

/-- Corollary D.31 (Forbidden protocols). Exactly |R₀| equations determine the new potentials.
The remaining equations of this step are its tests. -/
structure Step (P : Data R C S T) (p : BottomEnds R T) where
  determining : Finset (R ⊕ C)
  tests : Finset (R ⊕ C)
  separate : Disjoint determining tests
  count : determining.card = Fintype.card R
  unique : ∀ x z old, ∃! new, StepEquations P p determining x z old new

variable {P : Data R C S T} {b : BottomEnds R T}

/-- Corollary D.31 (Forbidden protocols). Substitute the unique new potentials for a single step. -/
def Step.next (s : Step P b) (x : R → ZMod 2) (z : T → ZMod 2) (old : R → ZMod 2) :=
  Classical.choose (s.unique x z old).exists

/-- Corollary D.31 (Forbidden protocols). Run steps in order from their starting shore. -/
def runSteps (steps : List (Step P b)) (x : R → ZMod 2) (z : T → ZMod 2) (v : R → ZMod 2) :=
  steps.foldl (fun old s ↦ s.next x z old) v

/-- Corollary D.31 (Forbidden protocols). The tests at every step hold after substitution. -/
def StepTests (x : R → ZMod 2) (z : T → ZMod 2) (old : R → ZMod 2) :
    List (Step P b) → Prop
  | [] => True
  | s :: rest => StepEquations P b s.tests x z old (s.next x z old) ∧
      StepTests x z (s.next x z old) rest

/-- Corollary D.31 (Forbidden protocols). The bottom and top lists end at l₀ and l₀ + 1.
Their lengths sum to m − 1. Middle tests are vertical copies. -/
structure Protocol (P : Data R C S T) (p : BottomEnds R T) where
  bottom : List (Step P p)
  top : List (Step P p)
  middle : Finset R

/-- Corollary D.31 (Forbidden protocols). A reading may be determining or a test on either shore. -/
def Protocol.UsesReading (F : Protocol P b) : Prop :=
  ∃ s ∈ F.bottom ++ F.top, ∃ c, Sum.inr c ∈ s.determining ∪ s.tests

/-- Corollary D.31 (Forbidden protocols). Count all step tests and middle copies. -/
def Protocol.testCount (F : Protocol P b) :=
  ((F.bottom ++ F.top).map fun s ↦ s.tests.card).sum + F.middle.card

/-- Corollary D.31 (Forbidden protocols). Substitute from p and q = p + x and compare the
resulting middle values at the selected rows. -/
def Protocol.Tests (F : Protocol P b) (x : R → ZMod 2) (z : T → ZMod 2) : Prop :=
  let u := b (x, z)
  let v := u + x
  StepTests x z u F.bottom ∧ StepTests x z v F.top ∧
  ∀ i ∈ F.middle, runSteps F.bottom x z u i = runSteps F.top x z v i

/-- Corollary D.31 (Forbidden protocols) and Lemma D.36 (Forbidden partitions). For every z
there is a unique solution x, and its output is zero. Uniqueness is among all solutions,
irrespective of output. -/
def UniqueZeroOutput (P : Data R C S T) (system : (R → ZMod 2) → (T → ZMod 2) → Prop) : Prop :=
  ∀ z, ∃ x, system x z ∧ (∀ y, system y z → y = x) ∧ x ᵥ* P.YIn = 0

end Systems

/-- Section D.13 (Bounded site counts). The terminal bit is false for pᵢ and true for qᵢ.
In the proof of Theorem 9.1, flipping the bit sends pᵢ to reading (i,1) and qᵢ to (i,0). -/
abbrev Terminal (n : ℕ) := Fin n × Bool

/-- Section D.13 (Bounded site counts). Integrate consecutive differences from the first site to
obtain pᵢ, and add xᵢ to obtain qᵢ. -/
def terminalValues [Fintype T] (P : PathData n S T) (x : Fin n → ZMod 2) (z : T → ZMod 2)
    (u : Terminal n) : ZMod 2 :=
  let diff := x ᵥ* P.A₀ + z ᵥ* P.YOut
  let p := ∑ j : Fin (n - 1), if j.val < u.1.val then diff j else 0
  p + if u.2 then x u.1 else 0

/-- Section D.13 (Bounded site counts). The grid Γₘ has horizontal edges between sites and
vertical edges between levels. -/
def GridEdge (u v : Fin n × Fin (m + 1)) : Prop :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1

/-- Lemma D.36 (Forbidden partitions). A surjection onto n labels specifies the parts.
Each part occupies a connected set of grid vertices with exactly the indicated bottom
and top terminals. -/
def Realizable (part : Terminal n → Fin n) : Prop :=
  Surjective part ∧ ∃ m : ℕ, 2 ≤ m ∧ ∃ D : Fin n → Set (Fin n × Fin (m + 1)),
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
    (∀ i, ∀ u ∈ D i, ∀ v ∈ D i,
      Relation.ReflTransGen (fun a b ↦ a ∈ D i ∧ b ∈ D i ∧ GridEdge a b) u v) ∧
    ∀ i u, (u.1, if u.2 then Fin.last m else 0) ∈ D i ↔ part u = i

/-- Lemma D.36 (Forbidden partitions). The through partition pairs pᵢ with qᵢ at each site. -/
def Through (part : Terminal n → Fin n) : Prop :=
  ∀ u v, part u = part v ↔ u.1 = v.1

/-- Lemma D.36 (Forbidden partitions). Equate all terminal values in each part. -/
def PartitionSystem [Fintype T] (P : PathData n S T) (part : Terminal n → Fin n)
    (x : Fin n → ZMod 2) (z : T → ZMod 2) : Prop :=
  ∀ u v, part u = part v → terminalValues P x z u = terminalValues P x z v

/-- Lemma D.38 (Bounded site count) and Lemma D.42 (Pairing readings). A perfect matching is
its fixed-point-free mate involution. -/
def PerfectMatching (ι : I → I) : Prop := Involutive ι ∧ ∀ i, ι i ≠ i

/-- Lemma D.38 (Bounded site count). Positions around p₁,…,pₙ,qₙ,…,q₁, starting at zero. -/
def cyclicIndex (u : Terminal n) : ℕ :=
  if u.2 then 2 * n - 1 - u.1.val else u.1.val

/-- Lemma D.38 (Bounded site count). The last terminal is followed by the first. -/
def Follows (u v : Terminal n) : Prop := (cyclicIndex u + 1) % (2 * n) = cyclicIndex v

/-- Lemma D.38 (Bounded site count). Count each of the 2n cyclic adjacencies at its initial
terminal. The image may have either orientation. -/
def brokenAdjacencies (ι : Terminal n → Terminal n) : Set (Terminal n) :=
  {u | ∃ v, Follows u v ∧ ¬ (Follows (ι u) (ι v) ∨ Follows (ι v) (ι u))}

/-- Lemma D.38 (Bounded site count). At z = 0 the space of equal values on matched terminals
has codimension at most a in the n-dimensional space of totals. -/
def MatchedCodimension [Fintype T] (P : PathData n S T) (ι : Terminal n → Terminal n)
    (a : ℕ) : Prop :=
  ∃ X : BinarySpace (Fin n), n - finrank (ZMod 2) X ≤ a ∧
    ∀ x, x ∈ X ↔ ∀ u, terminalValues P x 0 u = terminalValues P x 0 (ι u)

/-- Section D.14 (Switches on induced paths). The site and tie enumerations of an induced two-way
infinite path. Tie cⱼ is adjacent precisely to sites j and j + 1. -/
structure InducedPath (P : Data R C S T) where
  site : ℤ → R
  tie : ℤ → C
  sites : Injective site
  ties : Injective tie
  induced : ∀ i j, P.jump (site i) (tie j) = 1 ↔ i = j ∨ i = j + 1

variable {P : Data R C S T}

/-- Claim D.40 (No exchange). Rows of the finite segment [l,r], with the optional extra row r₀. -/
def segmentRows (L : InducedPath P) (l r : ℤ) (r₀ : Option R) : Finset R :=
  (Finset.Icc l r).image L.site ∪ r₀.toFinset

/-- Claim D.40 (No exchange). Include all ties inside the segment and the outside column b. -/
def segmentCols (L : InducedPath P) (l r : ℤ) (b : C) : Finset C :=
  insert b ((Finset.Ico l r).image L.tie)

/-- Claim D.40 (No exchange). Use the same bottom ends as on an admissible path, with the extra
row included in the totals and its bottom end set to zero. -/
def SegmentBottom [Fintype T] (L : InducedPath P) (l r : ℤ) (r₀ : Option R)
    (p : BottomEnds (segmentRows L l r r₀) T) : Prop :=
  ∀ x z, (∀ i, (i : ↥(segmentRows L l r r₀)).val = L.site l → p (x, z) i = 0) ∧
    (∀ i, some i.val = r₀ → p (x, z) i = 0) ∧
    ∀ j ∈ Finset.Ico l r, ∀ i i', i.val = L.site j → i'.val = L.site (j + 1) →
      p (x, z) i + p (x, z) i' =
        (x ᵥ* P.A₀.submatrix Subtype.val id + z ᵥ* P.YOut) (L.tie j)

/-- Claim D.40 (No exchange). The same input and output sites work on every containing segment.
The operations may depend on the segment. They have no tests and hold every site outside I₀.
They restore the extra value and reverse the two specified signals identically in the initial
potentials and parameters. -/
def Exchange [Fintype T] (L : InducedPath P) (b : C) (r₀ : Option R) (I₀ : Finset ℤ) : Prop :=
  ∃ a₁ ∈ I₀, ∃ a₂ ∈ I₀, ∃ o₁ ∈ I₀, ∃ o₂ ∈ I₀, a₁ < a₂ ∧ o₁ < o₂ ∧
    ∀ l r : ℤ, I₀ ⊆ Finset.Icc l r →
      let R₀ := segmentRows L l r r₀
      let Q := P.restrict R₀ (segmentCols L l r b)
      ∃ p : BottomEnds R₀ T, SegmentBottom L l r r₀ p ∧ ∃ ops : List (Step Q p),
        (∀ s ∈ ops, s.tests = ∅ ∧
          ∀ i : R₀, i.val ∉ L.site '' (I₀ : Set ℤ) → some i.val ≠ r₀ →
            Sum.inl i ∈ s.determining) ∧
        ∀ x z v,
          let w := runSteps ops x z v
          (∀ i : R₀, some i.val = r₀ → w i = v i) ∧
          (∀ i j : R₀, i.val = L.site o₁ → j.val = L.site a₂ → w i = v j) ∧
          (∀ i j : R₀, i.val = L.site o₂ → j.val = L.site a₁ → w i = v j)

/-- Lemma D.41 (Alignment). Index the sites and ties of one path consecutively along ℤ, with
rows at even indices. The origin and direction are free. -/
def ConsecutiveIndex (u v : ℤ → ℤ) : Prop :=
  (∀ j, Even (u j) ∧ Odd (v j)) ∧
    ((∀ j, v j = u j + 1 ∧ u (j + 1) = v j + 1) ∨
     (∀ j, v j = u j - 1 ∧ u (j + 1) = v j - 1))

/-- Section D.16 (Pairing readings). False denotes the earlier reading (i,0), true the later (i,1).
The proof of Theorem 9.1 flips the bit to send (i,0) to terminal qᵢ and (i,1) to pᵢ. -/
abbrev Reading (n : ℕ) := Fin n × Bool

/-- Lemma D.42 (Pairing readings). The rows of the reading array are A⁰ᵢ and A¹ᵢ for each site i. -/
def readingArray (P : PathData n S T) : Matrix (Reading n) (Fin (n - 1)) (ZMod 2) :=
  Matrix.of fun u j ↦ if u.2 then P.A₁ u.1 j else P.A₀ u.1 j

/-- Lemma D.42 (Pairing readings). Neighboring readings have the same bit at successive sites. -/
def NeighborReadings (u v : Reading n) : Prop :=
  u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)

/-- Lemma D.42 (Pairing readings). Count an unordered pair only at its smaller site. -/
def brokenReadings (ι : Reading n → Reading n) : Set (Reading n) :=
  {u | ∃ v, u.1 < v.1 ∧ NeighborReadings u v ∧ ¬ NeighborReadings (ι u) (ι v)}

/-- Lemma D.42 (Pairing readings). The row sum of u and its mate. -/
def pairSum (P : PathData n S T) (ι : Reading n → Reading n) (u : Reading n) :=
  (readingArray P).row u + (readingArray P).row (ι u)

section Proposals

variable {P : PathData n S T}

/-- Lemma D.42, Step 1 (Strands of readings). The two consecutive readings of a site make one
segment (T1). Distinct sites on the same strand are nonconsecutive (T2). -/
def ReadingStrands (L : Strands (readingArray P) K N) : Prop :=
  Uncrossed L ∧
  (∀ i, L.strand (i, false) = L.strand (i, true) ∧
    ∀ u, L.strand u = L.strand (i, false) →
      ¬ (min (L.pos (i, false)) (L.pos (i, true)) < L.pos u ∧
        L.pos u < max (L.pos (i, false)) (L.pos (i, true)))) ∧
  ∀ u v, L.strand u = L.strand v → u.1.val + 1 ≠ v.1.val

/-- Lemma D.42, Step 2 (The rule). A facing reading is the consecutive row across an outer gap.
The other neighbor within the segment has the same site and is excluded. -/
def Facing (L : Strands (readingArray P) K N) (u v : Reading n) : Prop :=
  u.1 ≠ v.1 ∧ L.strand u = L.strand v ∧
    ∀ w, L.strand w = L.strand u →
      ¬ (min (L.pos u) (L.pos v) < L.pos w ∧ L.pos w < max (L.pos u) (L.pos v))

/-- Lemma D.42, Step 2 (The rule). The ties that change at the gap from u to v. -/
def differing (P : PathData n S T) (u v : Reading n) :=
  {c | readingArray P u c ≠ readingArray P v c}

/-- Lemma D.42 (Pairing readings), rule (R1). A finite run has length two exactly when each tie
in it has a unique neighboring tie in the differing set. -/
def RunsOfTwo (D : Set (Fin (n - 1))) : Prop :=
  ∀ c ∈ D, ∃! c' : Fin (n - 1), c' ∈ D ∧ Nat.dist c.val c'.val = 1

/-- Lemma D.42 (Pairing readings), rule (R1). The two ties on the sides of a candidate
both differ. -/
def candidates (D : Set (Fin (n - 1))) : Set (Fin n) :=
  {j | (∃ c ∈ D, c.val + 1 = j.val) ∧ ∃ c ∈ D, c.val = j.val}

/-- Lemma D.42 (Pairing readings), rule (R2). True keeps the strand order and false reverses it. -/
def Before (forward : Bool) (x y : Fin (N + 1)) : Prop := if forward then x < y else y < x

/-- Lemma D.42 (Pairing readings), rule (R2). Orient T from u to v, choosing either allowable
orientation on each candidate strand. An earlier contact on T cannot be later on that strand. -/
def Oriented (L : Strands (readingArray P) K N) (u v : Reading n) (f : K → Bool) : Prop :=
  let a := L.strand u
  Before (f a) (L.pos u) (L.pos v) ∧
    ∀ j ∈ candidates (differing P u v),
      let b := L.strand (j, false)
      let common := {c | L.Contact a c ∧ L.Contact b c}
      ∀ c ∈ common, ∀ c' ∈ common, Before (f a) (L.gap a c) (L.gap a c') →
        ¬ Before (f b) (L.gap b c') (L.gap b c)

/-- Lemma D.42 (Pairing readings), rule (R2). For j ≺ j', tie cⱼ' changes on T(j), is not an
own tie of j, and agrees on j's segment with its value on the first row of the oriented strand. -/
def Precedes (L : Strands (readingArray P) K N) (f : K → Bool) (j j' : Fin n) : Prop :=
  let a := L.strand (j, false)
  j ≠ j' ∧ ∃ c : Fin (n - 1), c.val = j'.val ∧ L.Contact a c ∧
    c.val ≠ j.val ∧ c.val + 1 ≠ j.val ∧
    ∃ w, L.strand w = a ∧
      (∀ w', L.strand w' = a → ¬ Before (f a) (L.pos w') (L.pos w)) ∧
      ∀ bit, readingArray P (j, bit) c = readingArray P w c

/-- Lemma D.42 (Pairing readings), rules (R1)–(R3). For a facing pair and fixed orientations,
failure of a requirement gives no proposal. Otherwise take the facing reading if there are no
candidates, or the first reading of the least candidate. -/
def ProposalAt (L : Strands (readingArray P) K N) (u v : Reading n) (f : K → Bool)
    (out : Option (Reading n)) : Prop :=
  let D := differing P u v
  let J := candidates D
  let r := Precedes L f
  if RunsOfTwo D ∧ IsStrictTotalOrder (↥J) (fun i j ↦ r i.val j.val) then
    if J = ∅ then out = some v
    else ∃ j ∈ J, (∀ i ∈ J, i ≠ j → r j i) ∧ ∃ bit : Bool, out = some (j, bit) ∧
      Before (f (L.strand (j, bit))) (L.pos (j, bit)) (L.pos (j, !bit))
  else out = none

/-- Lemma D.42, Step 2 (The rule). Each reading with an outward gap uses the rule with an
allowable orientation. Readings without such a gap have no proposal. -/
def Proposals (L : Strands (readingArray P) K N) (F : Reading n → Option (Reading n)) : Prop :=
  ∀ u, ((¬ ∃ v, Facing L u v) ∧ F u = none) ∨
    ∃ v, Facing L u v ∧ ∃ f, Oriented L u v f ∧ ProposalAt L u v f (F u)

/-- Lemma D.42, Step 2 (The rule). A reading in a mutual pair proposes its mate and conversely. -/
def Mutual (F : Reading n → Option (Reading n)) (u : Reading n) : Prop :=
  ∃ v, F u = some v ∧ F v = some u

/-- Lemma D.42, Step 2 (The rule). Match the mutual pairs and pair off all remaining readings. -/
def Completes (F : Reading n → Option (Reading n)) (ι : Reading n → Reading n) : Prop :=
  PerfectMatching ι ∧ ∀ u, Mutual F u → F u = some (ι u)

/-- Lemma D.42, Claim (C3) (Broken mutual adjacencies). Count failures among successive pairs
whose two readings both belong to mutual pairs. -/
def brokenMutual (F : Reading n → Option (Reading n)) (ι : Reading n → Reading n) :=
  {u | Mutual F u ∧ ∃ v, Mutual F v ∧ u.1 < v.1 ∧ NeighborReadings u v ∧
    ¬ NeighborReadings (ι u) (ι v)}

end Proposals

/-! ### Lemma D.42, Step 3. Recurrent configurations and their limits

Use a copy of ℤ for the sites of each cluster and another for its ties. In path
coordinates these are 2i and 2j + 1. The origin and increasing direction here refer
to the original path. The indexing supplied by alignment in Step 4(e) is separate.
-/

/-- Lemma D.42, Step 3 (Limits). A site or tie role after identifying coincident offsets. The
first coordinate names its cluster and the second its index within that cluster. -/
abbrev ReadingRole (p : ℕ) := Fin p × ℤ

/-- Lemma D.42, Step 3 (Limits). A list of t configurations in one path. In configuration i the
origin of cluster P is at site origin i P. Only roles in the current ball use the site and tie
maps. The application chooses a finite set of b labels. -/
structure ReadingList (p s r k b t : ℕ) where
  n : ℕ
  N : ℕ
  path : PathData n (Fin s) (Fin r)
  strands : Strands (readingArray path) (Fin k) N
  origin : Fin t → Fin p → ℤ
  site : Fin t → ReadingRole p → Fin n
  tie : Fin t → ReadingRole p → Fin (n - 1)
  label : Fin t → Fin b

/-- Lemma D.42, Step 3 (Limits). A compatible family of colors. The q centers of the common
configuration are given in path coordinates. M records both readings within one configuration.
A stores the cross entries Ā⁰, Ā¹ via their jump, and the borders. In lt and side the first
role occurs earlier (.lt), in the same configuration (.eq) or later (.gt) than the second role.
A sample witnesses each radius and length. -/
structure ReadingLimit (p : ℕ) where
  s : ℕ
  r : ℕ
  k : ℕ
  b : ℕ
  q : ℕ
  center : Fin q → Fin p × ℤ
  label : Fin b
  A : Data (ReadingRole p) (ReadingRole p) (Fin s) (Fin r)
  M : Bool → Matrix (ReadingRole p) (ReadingRole p) (ZMod 2)
  strand : ReadingRole p → Fin k
  lt : Ordering → ReadingRole p → Bool → ReadingRole p → Bool → Prop
  side : Ordering → ReadingRole p → Bool → ReadingRole p → Option Bool
  sample : ∀ (_R t : ℕ), ReadingList p s r k b t

namespace ReadingLimit

variable (D : ReadingLimit p)

/-- Lemma D.42, Step 3 (Limits). The offsets of size at most R about the listed centers.
Different descriptions of the same position give just one element of the ball. -/
def ball (R : ℕ) : Set (Fin p × ℤ) :=
  {z | ∃ m, (D.center m).1 = z.1 ∧ |z.2 - (D.center m).2| ≤ (R : ℤ)}

/-- Lemma D.42, Step 3 (Limits). The even positions of the ball, written as site roles. -/
def sites (R : ℕ) : Set (ReadingRole p) :=
  {x | (x.1, 2 * x.2) ∈ D.ball R}

/-- Lemma D.42, Step 3 (Limits). The odd positions of the ball, written as tie roles. -/
def ties (R : ℕ) : Set (ReadingRole p) :=
  {y | (y.1, 2 * y.2 + 1) ∈ D.ball R}

/-- Lemma D.42, Step 3 (Limits). The balls avoid both end strips and are at distance at least
two from one another. Within each ball translation preserves distances in a cluster and
different clusters are beyond the cutoff 2R + 2. For the finitely many centers, exact
translations can be read at a sufficiently large radius and then restricted to R. -/
def Separated (R t : ℕ) : Prop :=
  let W := D.sample R t
  let pos := fun i (z : Fin p × ℤ) ↦ 2 * W.origin i z.1 + z.2
  ∀ i, ∀ z ∈ D.ball R,
    (R : ℤ) ≤ pos i z ∧ pos i z + R ≤ 2 * ((W.n : ℤ) - 1) ∧
    (∀ j, i ≠ j → ∀ z' ∈ D.ball R, 2 ≤ |pos i z - pos j z'|) ∧
    ∀ z' ∈ D.ball R, z.1 ≠ z'.1 → 2 * (R : ℤ) + 2 < |pos i z - pos i z'|

/-- Lemma D.42, Step 3 (Limits). Read off the single and ordered-pair colors on a list. The
contact code is absent for a constant column, true before the contact and false after it. Both
readings have the same cross entry by separation. -/
def Homogeneous (R t : ℕ) : Prop :=
  let W := D.sample R t
  let L := W.strands
  ∀ i, W.label i = D.label ∧
    (∀ y ∈ D.ties R, ((W.tie i y).val : ℤ) = W.origin i y.1 + y.2 ∧
      W.path.YOut.col (W.tie i y) = D.A.YOut.col y) ∧
    ∀ x ∈ D.sites R, ((W.site i x).val : ℤ) = W.origin i x.1 + x.2 ∧
      W.path.YIn.row (W.site i x) = D.A.YIn.row x ∧
      ∀ a : Bool, let u := (W.site i x, a)
        L.strand u = D.strand x ∧
        ∀ j, (∀ x' ∈ D.sites R, D.strand x = D.strand x' → ∀ b,
          D.lt (compare i j) x a x' b ↔ L.pos u < L.pos (W.site j x', b)) ∧
          ∀ y ∈ D.ties R, let c := W.tie j y
            readingArray W.path u c =
              (if i < j then D.A.A₀ x y else if j < i then D.A.A₁ x y else D.M a x y) ∧
            D.side (compare i j) x a y =
              if L.Contact (D.strand x) c then some (decide (L.pos u < L.gap (D.strand x) c))
              else none

/-- Lemma D.42, Step 3 (Limits). The same data restrict to homogeneous separated lists of every
length at each positive radius, with the fixed bounds of Step 1. Each cluster contains a
center. The lists themselves witness unbounded family size with bounded usage, since no
position occurs in two configurations of a list. -/
def Recurrent (h kTr : ℕ) : Prop :=
  1 ≤ h ∧ StrandBound h kTr ∧ D.k ≤ 2 * kTr ∧ Surjective (fun m ↦ (D.center m).1) ∧
  ∀ R t : ℕ, 1 ≤ R →
    let W := D.sample R t
    3 ≤ W.n ∧ AdmissiblePath h W.path ∧ ReadingStrands W.strands ∧
    D.Separated R t ∧ D.Homogeneous R t

/-- Lemma D.42, Step 4 (Structure of limits). Site x and tie y are consecutive in one cluster. -/
def Own (x y : ReadingRole p) : Prop :=
  x.1 = y.1 ∧ (x.2 = y.2 ∨ x.2 = y.2 + 1)

/-- Lemma D.42, Step 4(d) (Arcs). P ◁ Q means there is an arc from Q to P.
The first alternative has its column in Q, the second its row in Q. -/
def Earlier (P Q : Fin p) : Prop :=
  P ≠ Q ∧ ∃ (i j : ℤ) (a : Bool),
    (D.A.jump (P, i) (Q, j) = 1 ∧ D.M a (P, i) (Q, j) = D.A.A₀ (P, i) (Q, j)) ∨
    (D.A.jump (Q, i) (P, j) = 1 ∧ D.M a (Q, i) (P, j) = D.A.A₁ (Q, i) (P, j))

/-- Lemma D.42, Step 4(e) (Classes). The indexing of Lemma D.41 assigns u to
sites and v to ties. Edges require a common class and index difference one. -/
def Aligned (classes : Setoid (Fin p)) (u v : Fin p → ℤ → ℤ) : Prop :=
  (∀ P, ConsecutiveIndex (u P) (v P)) ∧
  ∀ P Q i j, D.A.jump (P, i) (Q, j) = 1 ↔ classes.r P Q ∧ |u P i - v Q j| = 1

/-- Lemma D.42, Step 4(f) (First readings). Use the order of the bit-zero
readings in two successive configurations to orient the strand of x. -/
def forward (x : ReadingRole p) : Bool := decide (D.lt .lt x false x false)

/-- Lemma D.42, Step 4(f) (First readings). Compare two readings along the
direction of progression. Reversing the arguments also reverses their time order. -/
def Before (d : Bool) (o : Ordering) (x : ReadingRole p) (a : Bool)
    (x' : ReadingRole p) (b : Bool) : Prop :=
  if d then D.lt o x a x' b else D.lt o.swap x' b x a

/-- Lemma D.42, Step 4(f) (First readings). The bit nearer the earlier segments. -/
def first (x : ReadingRole p) : Bool := decide (D.Before (D.forward x) .eq x true x false)

/-- Lemma D.42, Step 4(f) (Bracketing). The entire preceding segment and the
entire following segment are strictly on opposite sides of the middle contact. -/
def Bracketed (x y : ReadingRole p) : Prop :=
  ∀ a, D.side .lt x a y = some (D.forward x) ∧ D.side .gt x a y = some (!D.forward x)

/-- Lemma D.42, Step 4(g) (Gaps). The segment of x precedes that of x' in the
direction of progression of x. Check adjacency on the full strand in every
configuration containing both roles, including rows outside the recorded ball. -/
def AdjacentSegments (x x' : ReadingRole p) : Prop :=
  D.strand x = D.strand x' ∧ (∀ a b, D.Before (D.forward x) .eq x a x' b) ∧
  ∀ R t : ℕ, 1 ≤ R → x ∈ D.sites R → x' ∈ D.sites R →
    let W := D.sample R t
    ∀ i, ∃ a b, Facing W.strands (W.site i x, a) (W.site i x', b)

/-- Lemma D.42, Step 4(g) (Gaps). The tie differs across the outer gap
between the last reading of x and the first reading of x'. -/
def ChangesAtGap (x x' y : ReadingRole p) : Prop :=
  D.M (!D.first x) x y ≠ D.M (D.first x') x' y

end ReadingLimit

end UniqueMinor

open UniqueMinor

/-! ## Statements in paper order -/

/-- Lemma D.27 (Responses of blocks). In `BlockToeplitzZero`, `∑ j ∈ Finset.range t, Q ^ j = 0`
makes 𝒯ₜ nonsingular with zero response for repeated borders. For t ≥ 2 min(p, q), a homogeneous
family's digraph is acyclic and each B₀ entry matches B₊ or B₋. Monochromatic blocks are Ferrers. -/
theorem responsesOfBlocks {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
    (h : ℕ) (_hh : 1 ≤ h) (B : ChartData R C S T) (_hB : BorderedChart h B) :
    BlockToeplitzZero S T ∧
    (∀ {p q t : ℕ} (L : Blocks p q S T) (rows : Fin t → Fin p → R) (cols : Fin t → Fin q → C),
      2 * min p q ≤ t → Homogeneous B L rows cols →
        (∀ v, ¬ Relation.TransGen L.arc v v) ∧
        ∀ i j, L.B₀ i j = L.Bplus i j ∨ L.B₀ i j = L.Bminus i j) ∧
    MonochromaticFerrers B := by
  sorry

/-- Lemma D.28 (Charts of unique partitions). Under the hypotheses of Corollary 9.2,
C is independent, every basis S₀ of the minor extends by C, and the resulting basis
chart is bordered. A width w₀ on [Id | A] gives a prefix bound w₀ + 2h on M. -/
theorem chartsOfUniquePartitions {E : Type} [Fintype E] (h : ℕ) (_hh : 1 ≤ h)
    (M M' : Matroid E) (S C D : Set E) (ground : M.E = Set.univ) (ground' : M'.E = S)
    (binary : ∃ (r : ℕ) (U : Matrix (Fin r) E (ZMod 2)), Represents M U)
    (small : S.ncard ≤ h) (unique : UniquePartition M M' S C D) :
    M.Indep C ∧ ∀ S₀ : Set E, M'.IsBase S₀ →
      M.IsBase (C ∪ S₀) ∧ (∃ U, BasisChart M C S₀ U) ∧
      ∀ U, BasisChart M C S₀ U →
        let B := chartBlocks C D S S₀ U
        BorderedChart h B ∧
        ∀ w₀ : ℕ, pathWidth (identityRowSpace B.A) ≤ w₀ → PrefixOrder M (w₀ + 2 * h) := by
  sorry

/-- Lemma D.30 (Forbidden systems). A square system using a reading that has exactly
one solution for every parameter gives nonzero output for some parameter. -/
theorem forbiddenSystems {R C S T : Type} [Fintype S] [Fintype T]
    (P : Data R C S T) (hP : Admissible P) (R₀ : Finset R) (C₀ : Finset C)
    (m : ℕ) (_hm : 1 ≤ m) (𝒮 : Finset (Equation m R₀ C₀))
    (square : 𝒮.card = R₀.card * m) (reading : ∃ c l, Sum.inr (c, l) ∈ 𝒮)
    (unique : ∀ z, ∃! ξ, Solves (P.restrict R₀ C₀) 𝒮 z ξ) :
    ∃ z ξ, Solves (P.restrict R₀ C₀) 𝒮 z ξ ∧ totals ξ ᵥ* (P.restrict R₀ C₀).YIn ≠ 0 := by
  sorry

/-- Equation (D.2) (Reading in potentials). In the setting of forbidden systems the
reading at a level is its fixed form plus the jump evaluated on the potentials. -/
theorem readingInPotentials {R C S T : Type} [Fintype S] [Fintype T]
    (P : Data R C S T) (_hP : Admissible P) (R₀ : Finset R) (C₀ : Finset C)
    (m : ℕ) (_hm : 1 ≤ m) (p : BottomEnds R₀ T) (ξ : Increments m R₀)
    (z : T → ZMod 2) (c : C₀) (l : Fin (m + 1)) :
    let Q := P.restrict R₀ C₀
    ρ Q ξ z c l = ϑ Q p (totals ξ) z c + ∑ i, Q.jump i c * φ p ξ z l i := by
  sorry

/-- Corollary D.31 (Forbidden protocols). A protocol using a reading and having |R₀|
tests cannot reduce to a linear system with a unique solution of zero output for every
z. A submodule is the solution space of homogeneous linear equations in (x,z). -/
theorem forbiddenProtocols {R C S T : Type} [Fintype S] [Fintype T]
    (P : Data R C S T) (hP : Admissible P) (R₀ : Finset R) (C₀ : Finset C)
    (m : ℕ) (_hm : 1 ≤ m) (p : BottomEnds R₀ T) (F : Protocol (P.restrict R₀ C₀) p)
    (levels : F.bottom.length + F.top.length + 1 = m) :
    ¬ (F.UsesReading ∧ F.testCount = R₀.card ∧
      ∃ W : Submodule (ZMod 2) ((R₀ → ZMod 2) × (T → ZMod 2)),
        (∀ x z, F.Tests x z ↔ (x, z) ∈ W) ∧
        UniqueZeroOutput (P.restrict R₀ C₀) (fun x z ↦ (x, z) ∈ W)) := by
  sorry

/-- Observation D.32 (Bracketing). If a column distinguishes earlier and later copies,
there is a jump. Agreement with the later row gives a row-to-column arc and agreement
with the earlier row gives the reverse arc. -/
theorem bracketing {R C S T : Type} {p q t : ℕ} (B : ChartData R C S T)
    (L : Blocks p q S T) (rows : Fin t → Fin p → R) (cols : Fin t → Fin q → C)
    (ht : 3 ≤ t) (family : Homogeneous B L rows cols) (i : Fin p) (j : Fin q)
    (a b a' : Fin t) (early : a < b) (late : b < a')
    (different : B.A (rows a i) (cols b j) ≠ B.A (rows a' i) (cols b j)) :
    L.JumpEdge i j ∧
    (B.A (rows b i) (cols b j) = B.A (rows a' i) (cols b j) → L.arc (.inl i) (.inr j)) ∧
    (B.A (rows b i) (cols b j) = B.A (rows a i) (cols b j) → L.arc (.inr j) (.inl i)) := by
  sorry

/-- Lemma D.33 (Uncrossed strands). For a fixed positive border bound h, there is a k such that
the rows of each finite bordered chart of bound h split into at most k uncrossed strands. -/
theorem uncrossedStrands (h : ℕ) (_hh : 1 ≤ h) :
    ∃ k : ℕ, StrandBound h k := by
  sorry

/-- Lemma D.34 (Long jump paths). Sufficiently large path-width forces m homogeneous
copies on n rows and n − 1 columns with jump Ψₙ. -/
theorem longJumpPaths (h n m : ℕ) (_hh : 1 ≤ h) (_hn : 3 ≤ n) (_hm : 1 ≤ m) :
    ∃ w : ℕ, ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
      (B : ChartData R C S T), BorderedChart h B → w < pathWidth (identityRowSpace B.A) →
      ∃ (L : Blocks n (n - 1) S T) (rows : Fin m → Fin n → R) (cols : Fin m → Fin (n - 1) → C),
        Homogeneous B L rows cols ∧ L.Bplus + L.Bminus = Ψ n := by
  sorry

/-- Lemma D.34, Claim 1 (Cutting one itinerary). Assume the finite bordered chart,
(∗) and the uncrossed strands of the proof. Boundedly many gaps hit the hulls of
all packets of 3ℓ + 2 parallel returns on a given length ℓ = d + 1 itinerary.
The number of current strands bounds ℓ. -/
theorem cuttingOneItinerary (h n m d : ℕ) (_hh : 1 ≤ h) (_hn : 3 ≤ n) (_hm : 1 ≤ m) :
    ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
      [Fintype K] {N : ℕ} (B : ChartData R C S T) (L : Strands B.A K N) (τ : Fin (d + 2) → K),
      BorderedChart h B → ShortJumps B n m → Uncrossed L → Itinerary τ →
      ∃ H : Set (Fin (N + 1)), H.ncard ≤ r ∧ (∀ g ∈ H, L.IsGap (τ 0) g) ∧ HitsHulls L τ H := by
  sorry

/-- Lemma D.34, Claim 2 (Cutting in stages). In a finite bordered chart satisfying (∗),
start with uncrossed strands and make the simultaneous cuts of Claim 1 at stages 2 through n.
Every stage remains uncrossed. On the final strands every parallel family of length ℓ ≤ n
has fewer than 3ℓ + 2 members. -/
theorem cuttingInStages (h n m : ℕ) (_hh : 1 ≤ h) (_hn : 3 ≤ n) (_hm : 1 ≤ m)
    {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
    (B : ChartData R C S T) (_hB : BorderedChart h B) (_star : ShortJumps B n m)
    {K : ℕ → Type} [∀ j, Fintype (K j)] {N : ℕ} (L : ∀ j, Strands B.A (K j) N)
    (stages : CuttingStages n L) :
    (∀ j, 1 ≤ j → j ≤ n → Uncrossed (L j)) ∧ ShortReturns (L n) n := by
  sorry

/-- Lemma D.34, Claim 3 (Paths across a strand cut). Bounds k₁ and b depend only on h, n, m.
Every finite bordered chart satisfying (∗) admits the cuts of Claim 2 with at most k₁ strands
at each stage. For every sequence of cuts ending with at most k₁ strands, take any set 𝒯 of
final strands and cut one of them. At most b(|𝒯|) vertex-disjoint paths in Γ𝒯 cross the cut. -/
theorem pathsAcrossStrandCut (h n m : ℕ) (_hh : 1 ≤ h) (_hn : 3 ≤ n) (_hm : 1 ≤ m) :
    ∃ (k₁ : ℕ) (b : ℕ → ℕ), ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
      (B : ChartData R C S T), BorderedChart h B → ShortJumps B n m →
      (∃ (K : ℕ → Type) (_ : ∀ j, Fintype (K j)) (N : ℕ) (L : ∀ j, Strands B.A (K j) N),
        CuttingStages n L ∧ ∀ j, 1 ≤ j → j ≤ n → Fintype.card (K j) ≤ k₁) ∧
      ∀ {K : ℕ → Type} [∀ j, Fintype (K j)] {N : ℕ} (L : ∀ j, Strands B.A (K j) N),
      CuttingStages n L → Fintype.card (K n) ≤ k₁ →
      ∀ 𝒯 : Set (K n), ∀ a ∈ 𝒯, ∀ k t : ℕ, ∀ D : Fin t → Set (Vertex R C (K n) N),
        Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
        (∀ i, AcrossCut (L n) 𝒯 a k (D i)) → t ≤ b 𝒯.ncard := by
  sorry

/-- Corollary D.35 (Admissible paths). If the path-width of the finite bordered
charts is unbounded, every length n ≥ 3 occurs with the same border bound. -/
theorem admissiblePaths (h : ℕ)
    (unbounded : ∀ w : ℕ, ∃ (R C S T : Type) (_ : Fintype R) (_ : Fintype C)
      (_ : Fintype S) (_ : Fintype T) (B : ChartData R C S T),
      BorderedChart h B ∧ w < pathWidth (identityRowSpace B.A)) :
    ∀ n : ℕ, 3 ≤ n → ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T) (P : PathData n S T),
      AdmissiblePath h P := by
  sorry

/-- Lemma D.36 (Forbidden partitions). A realizable partition into n parts other
than the through partition cannot determine unique totals with zero output for every z. -/
theorem forbiddenPartitions {n h : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (P : PathData n S T) (hP : AdmissiblePath h P) (part : Terminal n → Fin n)
    (realizable : Realizable part) (other : ¬ Through part) :
    ¬ UniqueZeroOutput P (PartitionSystem P part) := by
  sorry

/-- Lemma D.37 (Higman's lemma). In an infinite sequence of finite words over a
finite alphabet, an earlier word occurs as a subsequence of a later one. The order
embedding selects its letter positions. -/
theorem higmansLemma {𝒜 : Type} [Fintype 𝒜] (n : ℕ → ℕ) (w : ∀ i, Fin (n i) → 𝒜) :
    ∃ a b, a < b ∧ ∃ e : Fin (n a) ↪o Fin (n b), ∀ j, w a j = w b (e j) := by
  sorry

/-- Lemma D.38 (Bounded site count). Bounded codimension of equality on the matched
terminals at z = 0 and boundedly many broken cyclic adjacencies give a uniform site bound. -/
theorem boundedSiteCount (a h : ℕ) :
    ∃ n₀ : ℕ, ∀ {n : ℕ} {S T : Type} [Fintype S] [Fintype T] (P : PathData n S T)
      (ι : Terminal n → Terminal n), AdmissiblePath h P → PerfectMatching ι →
      MatchedCodimension P ι a → (brokenAdjacencies ι).ncard ≤ a → n ≤ n₀ := by
  sorry

/-- Lemma D.39 (Switches on induced paths). The switches of an outside column or
row have diameter at most one in the site or tie numbering, so there are at most two
and they are consecutive. A singleton column switch forces both incident ties on
every outside row meeting that column. -/
theorem switchesOnInducedPaths {R C S T : Type} [Fintype S] [Fintype T]
    (P : Data R C S T) (hP : Admissible P) (L : InducedPath P) :
    (∀ b ∉ Set.range L.tie, ∀ i j, P.jump (L.site i) b = 1 → P.jump (L.site j) b = 1 →
      |i - j| ≤ 1) ∧
    (∀ r ∉ Set.range L.site, ∀ i j, P.jump r (L.tie i) = 1 → P.jump r (L.tie j) = 1 →
      |i - j| ≤ 1) ∧
    ∀ b ∉ Set.range L.tie, ∀ j, (∀ i, P.jump (L.site i) b = 1 ↔ i = j) →
      ∀ r ∉ Set.range L.site, P.jump r b = 1 →
        P.jump r (L.tie (j - 1)) = 1 ∧ P.jump r (L.tie j) = 1 := by
  sorry

/-- Claim D.40 (No exchange). In the proof of Lemma D.39 assume admissible data,
an induced two-way infinite path, a column outside it and optionally an outside row.
No finite interval supports an exchange on all containing segments. -/
theorem noExchange {R C S T : Type} [Fintype S] [Fintype T] (P : Data R C S T)
    (hP : Admissible P) (L : InducedPath P) (b : C) (_outside : b ∉ Set.range L.tie)
    (r₀ : Option R) (_extra : ∀ r, r₀ = some r → r ∉ Set.range L.site) (l r : ℤ) :
    ¬ Exchange L b r₀ (Finset.Icc l r) := by
  sorry

/-- Lemma D.41 (Alignment). Disjoint induced two-way infinite paths fall into classes.
There are no cross-class edges. Within a class align the paths consecutively, with
rows even and columns odd, so cross-path adjacency is exactly index difference one. -/
theorem alignment {R C S T : Type} [Fintype S] [Fintype T] (P : Data R C S T)
    (hP : Admissible P) (K : ℕ) (L : Fin K → InducedPath P)
    (_disjoint : Pairwise fun i j ↦ Disjoint (Set.range (L i).site) (Set.range (L j).site) ∧
      Disjoint (Set.range (L i).tie) (Set.range (L j).tie)) :
    ∃ (classes : Setoid (Fin K)) (u v : Fin K → ℤ → ℤ),
      (∀ i, ConsecutiveIndex (u i) (v i)) ∧
      ∀ i j, i ≠ j → ∀ a b,
        P.jump ((L i).site a) ((L j).tie b) = 1 ↔ classes.r i j ∧ |u i a - v j b| = 1 := by
  sorry

/-- Lemma D.42 (Pairing readings). There is a perfect matching whose row sums span
a space of bounded dimension and which breaks only boundedly many neighboring pairs. -/
theorem pairingReadings (h : ℕ) (_hh : 1 ≤ h) :
    ∃ k : ℕ, ∀ {n : ℕ} {S T : Type} [Fintype S] [Fintype T] (P : PathData n S T),
      3 ≤ n → AdmissiblePath h P → ∃ ι : Reading n → Reading n,
        PerfectMatching ι ∧
        finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (pairSum P ι))) ≤ k ∧
        (brokenReadings ι).ncard ≤ k := by
  sorry

/-- Lemma D.42, Step 1 (Strands of readings, T1–T2). Twice the bound of Lemma D.33
suffices for an uncrossed partition in which the readings of each site are consecutive
on one strand and neighboring sites lie on different strands. -/
theorem readingStrandsExist {h kTr n : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (_hh : 1 ≤ h) (_tr : StrandBound h kTr) (P : PathData n S T)
    (_hn : 3 ≤ n) (_hP : AdmissiblePath h P) :
    ∃ (K : Type) (_ : Fintype K) (N : ℕ) (L : Strands (readingArray P) K N),
      Fintype.card K ≤ 2 * kTr ∧ ReadingStrands L := by
  sorry

/-- Lemma D.42, Claim (C1) (Undefined proposals). Assume the path of length n ≥ 3,
the strand bound k₁ = 2kTr and (T1)–(T2) from Step 1, and the proposal rule of Step 2.
At most k₂ readings have no proposal. -/
theorem undefinedProposals (h kTr : ℕ) (_hh : 1 ≤ h) (_tr : StrandBound h kTr) :
    ∃ k₂ : ℕ, ∀ {n N : ℕ} {S T K : Type} [Fintype S] [Fintype T] [Fintype K]
      (P : PathData n S T) (L : Strands (readingArray P) K N) (F : Reading n → Option (Reading n)),
      3 ≤ n → AdmissiblePath h P → Fintype.card K ≤ 2 * kTr → ReadingStrands L → Proposals L F →
      {u | F u = none}.ncard ≤ k₂ := by
  sorry

/-- Lemma D.42, Claim (C2) (Nonmutual proposals). Assume the path of length n ≥ 3,
the strand bound k₁ = 2kTr and (T1)–(T2) from Step 1, and the proposal rule of Step 2.
At most k₂ readings with proposals lie outside mutual pairs. -/
theorem nonmutualProposals (h kTr : ℕ) (_hh : 1 ≤ h) (_tr : StrandBound h kTr) :
    ∃ k₂ : ℕ, ∀ {n N : ℕ} {S T K : Type} [Fintype S] [Fintype T] [Fintype K]
      (P : PathData n S T) (L : Strands (readingArray P) K N) (F : Reading n → Option (Reading n)),
      3 ≤ n → AdmissiblePath h P → Fintype.card K ≤ 2 * kTr → ReadingStrands L → Proposals L F →
      {u | F u ≠ none ∧ ¬ Mutual F u}.ncard ≤ k₂ := by
  sorry

/-- Lemma D.42, Claim (C3) (Broken mutual adjacencies). Assume the path of length n ≥ 3,
the strand bound k₁ = 2kTr and (T1)–(T2) from Step 1, and the proposal rule of Step 2 with a
matching completing the mutual pairs.
At most k₂ neighboring pairs in mutual pairs are broken. -/
theorem brokenMutualPairs (h kTr : ℕ) (_hh : 1 ≤ h) (_tr : StrandBound h kTr) :
    ∃ k₂ : ℕ, ∀ {n N : ℕ} {S T K : Type} [Fintype S] [Fintype T] [Fintype K]
      (P : PathData n S T) (L : Strands (readingArray P) K N) (F : Reading n → Option (Reading n)),
      3 ≤ n → AdmissiblePath h P → Fintype.card K ≤ 2 * kTr → ReadingStrands L → Proposals L F →
      ∀ ι : Reading n → Reading n, Completes F ι → (brokenMutual F ι).ncard ≤ k₂ := by
  sorry

/-- Lemma D.42, Claim (C4) (Distinct mutual sums). Assume the path of length n ≥ 3,
the strand bound k₁ = 2kTr and (T1)–(T2) from Step 1, and the proposal rule of Step 2 with a
matching completing the mutual pairs.
The row sums over mutual pairs take at most k₂ values. -/
theorem distinctMutualSums (h kTr : ℕ) (_hh : 1 ≤ h) (_tr : StrandBound h kTr) :
    ∃ k₂ : ℕ, ∀ {n N : ℕ} {S T K : Type} [Fintype S] [Fintype T] [Fintype K]
      (P : PathData n S T) (L : Strands (readingArray P) K N) (F : Reading n → Option (Reading n)),
      3 ≤ n → AdmissiblePath h P → Fintype.card K ≤ 2 * kTr → ReadingStrands L → Proposals L F →
      ∀ ι : Reading n → Reading n, Completes F ι →
        (pairSum P ι '' {u | Mutual F u}).ncard ≤ k₂ := by
  sorry

/-- Lemma D.42, Step 4(a) (Consecutive roles). Each own tie of a site role
is adjacent to it in the limit jump graph. -/
theorem limitConsecutiveJump {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (x y : ReadingRole p) (_own : ReadingLimit.Own x y) :
    D.A.jump x y = 1 := by
  sorry

/-- Lemma D.42, Step 4(b) (Cluster type). On all consecutive pairs of a given
cluster, M⁰ always agrees with Ā⁰ or always agrees with Ā¹. -/
theorem limitClusterType {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (P : Fin p) :
    (∀ i j : ℤ, i = j ∨ i = j + 1 → D.M false (P, i) (P, j) = D.A.A₀ (P, i) (P, j)) ∨
    (∀ i j : ℤ, i = j ∨ i = j + 1 → D.M false (P, i) (P, j) = D.A.A₁ (P, i) (P, j)) := by
  sorry

/-- Lemma D.42, Step 4(c) (Induced paths). Within each cluster the edges are
exactly the consecutive site and tie pairs of its two-way infinite path. -/
theorem limitClusterInduced {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (P : Fin p) (i j : ℤ) :
    D.A.jump (P, i) (P, j) = 1 ↔ i = j ∨ i = j + 1 := by
  sorry

/-- Lemma D.42, Step 4(d) (Arcs between clusters). If any arc points from Q to P,
no arc between the two clusters points back. -/
theorem limitClusterArcs {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (P Q : Fin p) : D.Earlier P Q → ¬ D.Earlier Q P := by
  sorry

/-- Lemma D.42, Step 4(e) (Classes). The clusters admit the indexing of Lemma D.41.
Distinct clusters in a class are joined by edges and ◁ strictly totally orders each class. -/
theorem limitClusterClasses {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr) :
    ∃ (classes : Setoid (Fin p)) (u v : Fin p → ℤ → ℤ), D.Aligned classes u v ∧
      (∀ P Q, P ≠ Q → classes.r P Q → ∃ i j, D.A.jump (P, i) (Q, j) = 1) ∧
      ∀ P, IsStrictTotalOrder {Q // classes.r P Q} (fun Q Q' ↦ D.Earlier Q.val Q'.val) := by
  sorry

/-- Lemma D.42, Step 4(f) (First readings). Segments progress strictly. On own
ties the first and last readings see Ā⁰ and Ā¹, with the contact inside the segment.
The first bit is constant on a cluster. For any tie, jumping is equivalent to bracketing. -/
theorem limitFirstReadings {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (x : ReadingRole p) :
    (∀ a b, D.Before (D.forward x) .lt x a x b) ∧
    D.Before (D.forward x) .eq x (D.first x) x (!D.first x) ∧
    (∀ y, ReadingLimit.Own x y →
      D.side .eq x (D.first x) y = some (D.forward x) ∧
      D.side .eq x (!D.first x) y = some (!D.forward x) ∧
      D.M (D.first x) x y = D.A.A₀ x y ∧ D.M (!D.first x) x y = D.A.A₁ x y) ∧
    (∀ x' : ReadingRole p, x.1 = x'.1 → D.first x = D.first x') ∧
    ∀ y, D.A.jump x y = 1 ↔ D.Bracketed x y := by
  sorry

/-- Lemma D.42, Step 4(g) (Gaps). Adjacent segments progress together on distinct,
ordered clusters at the same index. Each site meets the other's own ties. The ties
changing at the gap are exactly the two neighboring indices of every intervening
cluster, with Ā⁰ on the preceding segment and Ā¹ on the following one. -/
theorem limitGaps {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (classes : Setoid (Fin p)) (u v : Fin p → ℤ → ℤ) (_aligned : D.Aligned classes u v)
    (x x' : ReadingRole p) (_gap : D.AdjacentSegments x x') :
    D.forward x = D.forward x' ∧ (∀ a b, D.Before (D.forward x) .lt x' a x b) ∧
    (∀ y, ReadingLimit.Own x' y → D.A.jump x y = 1 ∧ ∀ a, D.M a x y = D.A.A₀ x y) ∧
    (∀ y, ReadingLimit.Own x y → D.A.jump x' y = 1) ∧
    x.1 ≠ x'.1 ∧ classes.r x.1 x'.1 ∧ u x.1 x.2 = u x'.1 x'.2 ∧ D.Earlier x.1 x'.1 ∧
    (∀ y, D.ChangesAtGap x x' y →
      D.A.jump x y = 1 ∧ D.A.jump x' y = 1 ∧ classes.r x.1 y.1 ∧
      ∀ a, D.M a x y = D.A.A₀ x y ∧ D.M a x' y = D.A.A₁ x' y) ∧
    ∀ y, D.ChangesAtGap x x' y ↔
      D.Earlier x.1 y.1 ∧ D.Earlier y.1 x'.1 ∧ |u x.1 x.2 - v y.1 y.2| = 1 := by
  sorry

end GroupOptimization.DeltaModularIP
