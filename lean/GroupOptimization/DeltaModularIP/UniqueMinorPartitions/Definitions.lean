import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Timed.Band
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.TerminalGrid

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

/-- Definition D.29. A¹ is read when the row occurs later than the column. -/
def Data.A₁ (P : Data R C S T) := P.A₀ + P.jump

/-- Definition D.29. An occurrence list has one index per occurrence. Only comparisons
of row and column times matter. Integer ranks suffice for distinct real times. Ties in
the ranks are resolved by placing columns first and ordering each kind arbitrarily,
which gives a list with distinct times and the same array. -/
def Data.array (P : Data R C S T) (i : I → R) (j : J → C) (x : I → ℤ) (y : J → ℤ) :
    ChartData I J S T :=
  ⟨Matrix.of fun a b ↦ if y b ≤ x a then P.A₁ (i a) (j b) else P.A₀ (i a) (j b),
    P.YIn.submatrix i id, P.YOut.submatrix id j⟩

/-- Definition D.29. Every finite occurrence array is a bordered chart. -/
def Admissible (P : Data R C S T) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (i : I → R) (j : J → C) (x : I → ℤ) (y : J → ℤ),
    NonzeroResponses (P.array i j x y)

/-- Definition D.29 (Admissible data). The same two border sizes apply to every
occurrence array, independently of the number of occurrences. -/
def AdmissibleData [Fintype S] [Fintype T] (h : ℕ) (P : Data R C S T) : Prop :=
  Fintype.card S ≤ h ∧ Fintype.card T ≤ h ∧ Admissible P

/-- Definition D.29. The path incidence matrix Ψₙ has ones at the two sites of each tie. -/
def Ψ (n : ℕ) : Matrix (Fin n) (Fin (n - 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0

/-- Definition D.29. Path data have n sites and n − 1 ties, numbered from zero. -/
abbrev PathData (n : ℕ) (S T : Type) := Data (Fin n) (Fin (n - 1)) S T

/-- Definition D.29 (Admissible paths). The jump graph is exactly the given path. -/
def AdmissiblePath [Fintype S] [Fintype T] (h : ℕ) (P : PathData n S T) : Prop :=
  AdmissibleData h P ∧ P.jump = Ψ n

/-- Section D.10. Restrict to the finite sets R₀ and C₀ of rows and columns in a system. -/
def Data.restrict (P : Data R C S T) (R₀ : Finset R) (C₀ : Finset C) : Data R₀ C₀ S T :=
  ⟨P.A₀.submatrix Subtype.val Subtype.val, P.jump.submatrix Subtype.val Subtype.val,
    P.YIn.submatrix Subtype.val id, P.YOut.submatrix id Subtype.val⟩

section Systems

variable [Fintype R] [Fintype T]

/-- Section D.10. An increment at index u belongs to level u + 1. -/
abbrev Increments (m : ℕ) (R : Type) := Fin m → R → ZMod 2

/-- Section D.10. Totals x are sums over all levels. -/
def totals (ξ : Increments m R) := ∑ u, ξ u

/-- Section D.10. Reading ρ of column c at level l. The indices u < l correspond
to increments at levels at most l. -/
def ρ (P : Data R C S T) (ξ : Increments m R) (z : T → ZMod 2) (c : C) (l : Fin (m + 1)) :=
  (z ᵥ* P.YOut) c + ∑ i,
    ((P.A₀ i c * ∑ u : Fin m, (if l.val ≤ u.val then ξ u i else 0)) +
     (P.A₁ i c * ∑ u : Fin m, (if u.val < l.val then ξ u i else 0)))

/-- Lemma D.30. The two kinds of equations set an increment or a reading to zero. -/
abbrev Equation (m : ℕ) (R C : Type) := (R × Fin m) ⊕ (C × Fin (m + 1))

/-- Lemma D.30. All the selected equations hold at the given parameter z. -/
def Solves (P : Data R C S T) (𝒮 : Finset (Equation m R C)) (z : T → ZMod 2)
    (ξ : Increments m R) : Prop :=
  ∀ e ∈ 𝒮, Sum.elim (fun a ↦ ξ a.2 a.1) (fun b ↦ ρ P ξ z b.1 b.2) e = 0

/-- Section D.10. A family of bottom ends pᵢ is a linear map of (x,z). -/
abbrev BottomEnds (R T : Type) := ((R → ZMod 2) × (T → ZMod 2)) →ₗ[ZMod 2] (R → ZMod 2)

/-- Equation (D.2). At level l add the increments through l to the bottom ends. -/
def φ (p : BottomEnds R T) (ξ : Increments m R) (z : T → ZMod 2) (l : Fin (m + 1)) :=
  p (totals ξ, z) + ∑ u : Fin m, if u.val < l.val then ξ u else 0

/-- Equation (D.2). The fixed part ϑ of the readings for the chosen bottom ends. -/
def ϑ (P : Data R C S T) (p : BottomEnds R T) (x : R → ZMod 2) (z : T → ZMod 2) :=
  z ᵥ* P.YOut + x ᵥ* P.A₀ + p (x, z) ᵥ* P.jump

/-- Section D.10. One step imposes vertical copies (left) and zero readings (right)
at the new level, in either direction. -/
def StepEquations (P : Data R C S T) (p : BottomEnds R T) (E : Finset (R ⊕ C))
    (x : R → ZMod 2) (z : T → ZMod 2) (old new : R → ZMod 2) : Prop :=
  ∀ e ∈ E, Sum.elim (fun i ↦ new i = old i) (fun c ↦ ϑ P p x z c + (new ᵥ* P.jump) c = 0) e

/-- Corollary D.31. Exactly |R₀| equations determine the new potentials. The remaining
equations of this step are its tests. -/
structure Step (P : Data R C S T) (p : BottomEnds R T) where
  determining : Finset (R ⊕ C)
  tests : Finset (R ⊕ C)
  separate : Disjoint determining tests
  count : determining.card = Fintype.card R
  unique : ∀ x z old, ∃! new, StepEquations P p determining x z old new

variable {P : Data R C S T} {b : BottomEnds R T}

/-- Corollary D.31. Substitute the unique new potentials for a single step. -/
def Step.next (s : Step P b) (x : R → ZMod 2) (z : T → ZMod 2) (old : R → ZMod 2) :=
  Classical.choose (s.unique x z old).exists

/-- Corollary D.31. Evaluate a sequence of steps in the order taken from its shore. -/
def runSteps (steps : List (Step P b)) (x : R → ZMod 2) (z : T → ZMod 2) (v : R → ZMod 2) :=
  steps.foldl (fun old s ↦ s.next x z old) v

/-- Corollary D.31. The tests at every step hold after substitution. -/
def StepTests (x : R → ZMod 2) (z : T → ZMod 2) (old : R → ZMod 2) :
    List (Step P b) → Prop
  | [] => True
  | s :: rest => StepEquations P b s.tests x z old (s.next x z old) ∧
      StepTests x z (s.next x z old) rest

/-- Corollary D.31. The bottom list ends at l₀ and the top list at l₀ + 1, hence
m is the sum of their lengths plus one. Middle tests are vertical copies. -/
structure Protocol (P : Data R C S T) (p : BottomEnds R T) where
  bottom : List (Step P p)
  top : List (Step P p)
  middle : Finset R

/-- Corollary D.31. A reading may be determining or a test on either shore. -/
def Protocol.UsesReading (F : Protocol P b) : Prop :=
  ∃ s ∈ F.bottom ++ F.top, ∃ c, Sum.inr c ∈ s.determining ∪ s.tests

/-- Corollary D.31. Count the extra equations at all steps and the middle copies. -/
def Protocol.testCount (F : Protocol P b) :=
  ((F.bottom ++ F.top).map fun s ↦ s.tests.card).sum + F.middle.card

/-- Corollary D.31. Substitute from p and q = p + x and compare the resulting middle
values at the selected rows. -/
def Protocol.Tests (F : Protocol P b) (x : R → ZMod 2) (z : T → ZMod 2) : Prop :=
  let u := b (x, z)
  let v := u + x
  StepTests x z u F.bottom ∧ StepTests x z v F.top ∧
  ∀ i ∈ F.middle, runSteps F.bottom x z u i = runSteps F.top x z v i

/-- Corollary D.31 and Lemma D.36. For every z there is a unique solution x, and
its output is zero. Uniqueness is among all solutions, irrespective of output. -/
def UniqueZeroOutput (P : Data R C S T) (system : (R → ZMod 2) → (T → ZMod 2) → Prop) : Prop :=
  ∀ z, ∃ x, system x z ∧ (∀ y, system y z → y = x) ∧ x ᵥ* P.YIn = 0

end Systems

/-- Section D.11. A jump edge joins roles whose two cross blocks disagree. -/
def Blocks.JumpEdge (B : Blocks p q S T) (i : Fin p) (j : Fin q) : Prop :=
  B.Bplus i j ≠ B.Bminus i j

/-- Section D.11. Assign each row a strand and a position. Each column is constant
on either side of its threshold on that strand, changing at most once. Gaps are
numbered just after their preceding rows. Unused positions and empty strands are allowed. -/
structure Strands (A : Matrix R C (ZMod 2)) (K : Type) (N : ℕ) where
  strand : R → K
  pos : R → Fin (N + 1)
  gap : K → C → Fin (N + 1)
  initial : K → C → ZMod 2
  distinct : ∀ i j, strand i = strand j → pos i = pos j → i = j
  values : ∀ a i c, strand i = a → (A i c = initial a c ↔ pos i < gap a c)

variable {A : Matrix R C (ZMod 2)}

/-- Section D.11. A threshold is a contact precisely when rows lie on both sides. -/
def Strands.Contact (L : Strands A K N) (a : K) (c : C) : Prop :=
  (∃ i, L.strand i = a ∧ L.pos i < L.gap a c) ∧ ∃ i, L.strand i = a ∧ L.gap a c ≤ L.pos i

/-- Section D.11. An actual gap is indexed by one plus the position just before it. -/
def Strands.IsGap (L : Strands A K N) (a : K) (g : Fin (N + 1)) : Prop :=
  (∃ i, L.strand i = a ∧ (L.pos i).val + 1 = g.val) ∧ ∃ j, L.strand j = a ∧ g ≤ L.pos j

/-- Section D.11. On each pair of strands the common contacts weakly agree or weakly
reverse. We require the canonical numbering only for thresholds giving contacts. -/
def Uncrossed (L : Strands A K N) : Prop :=
  (∀ a c, L.Contact a c → ∃ i, L.strand i = a ∧ (L.pos i).val + 1 = (L.gap a c).val) ∧
  ∀ a b,
    let common := {c | L.Contact a c ∧ L.Contact b c}
    (∀ i ∈ common, ∀ j ∈ common, L.gap a i < L.gap a j → L.gap b i ≤ L.gap b j) ∨
    (∀ i ∈ common, ∀ j ∈ common, L.gap a i < L.gap a j → L.gap b j ≤ L.gap b i)

/-- Lemma D.33. A common bound k on the number of uncrossed strands needed for
all finite charts of border bound h. Step 1 of Lemma D.42 uses twice this bound. -/
def StrandBound (h k : ℕ) : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
    (B : ChartData R C S T), BorderedChart h B →
    ∃ (K : Type) (_ : Fintype K) (N : ℕ) (L : Strands B.A K N),
      Fintype.card K ≤ k ∧ Uncrossed L

/-- Lemma D.34, hypothesis (∗). One step between row roles uses two edges of the jump
graph. For connected rows there is a walk with fewer than n − 1 such steps. -/
def ShortJumps (B : ChartData R C S T) (n m : ℕ) : Prop :=
  ∀ {p q t : ℕ} (L : Blocks p q S T) (rows : Fin t → Fin p → R) (cols : Fin t → Fin q → C),
    m ≤ t → Homogeneous B L rows cols →
    let step := fun i j ↦ ∃ c, L.JumpEdge i c ∧ L.JumpEdge j c
    ∀ i j, Relation.ReflTransGen step i j →
      ∃ d : ℕ, 2 * d < 2 * n - 2 ∧ ∃ u : Fin (d + 1) → Fin p,
        u 0 = i ∧ u (Fin.last d) = j ∧ ∀ k : Fin d, step (u k.castSucc) (u k.succ)

/-- Section D.12. A length d + 1 itinerary visits d distinct intermediate strands and
returns to the starting strand, recorded again in the last position. -/
def Itinerary (τ : Fin (d + 2) → K) : Prop :=
  1 ≤ d ∧ τ 0 = τ (Fin.last (d + 1)) ∧ Injective (fun i : Fin (d + 1) ↦ τ i.castSucc)

/-- Section D.12. For each return record the two extreme contacts on the initial strand. -/
def returnEnds (L : Strands A K N) (τ : Fin (d + 2) → K) (c : Fin (d + 1) → C) :=
  (L.gap (τ 0) (c 0), L.gap (τ (Fin.last (d + 1))) (c (Fin.last d)))

/-- Section D.12. Parallel returns use disjoint sets of columns. A single cut separates
all starts from all ends, and the closed spans at each intermediate strand are disjoint. -/
def ParallelReturns (L : Strands A K N) (τ : Fin (d + 2) → K) (c : Fin t → Fin (d + 1) → C) :
    Prop :=
  let start := fun a ↦ (returnEnds L τ (c a)).1
  let finish := fun a ↦ (returnEnds L τ (c a)).2
  (∀ i a, L.Contact (τ i.castSucc) (c a i) ∧ L.Contact (τ i.succ) (c a i)) ∧
  (∀ a b, a ≠ b → ∀ i j, c a i ≠ c b j) ∧ Injective start ∧ Injective finish ∧
  ((∀ a b, start a < finish b) ∨ (∀ a b, finish b < start a)) ∧
  ∀ i : Fin d,
    let x := fun a ↦ L.gap (τ i.succ.castSucc) (c a i.castSucc)
    let y := fun a ↦ L.gap (τ i.succ.castSucc) (c a i.succ)
    ∀ a b, a ≠ b →
      max (x a) (y a) < min (x b) (y b) ∨ max (x b) (y b) < min (x a) (y a)

/-- Claim 1 in Lemma D.34. Cutting a gap in the closed hull prevents a single piece
from retaining all the starts and ends of the packet. -/
def HitsHulls (L : Strands A K N) (τ : Fin (d + 2) → K) (H : Set (Fin (N + 1))) : Prop :=
  ∀ {t : ℕ} (c : Fin t → Fin (d + 1) → C), ParallelReturns L τ c → 3 * (d + 1) + 2 ≤ t →
    let ends := fun a ↦ returnEnds L τ (c a)
    ∃ g ∈ H, (∃ a, min (ends a).1 (ends a).2 ≤ g) ∧ (∃ a, g ≤ max (ends a).1 (ends a).2)

/-- Claim 2 in Lemma D.34. A stage cuts all strands simultaneously. Each new strand
inherits its order and thresholds, and precisely rows on the same side of all cuts stay
together. Every itinerary of length d + 1 has its packets cut as in Claim 1. -/
def CutStage (L : Strands A K N) (L' : Strands A J N) (d : ℕ) : Prop :=
  ∃ (H : K → Set (Fin (N + 1))) (parent : J → K),
    (∀ a, ∀ g ∈ H a, L.IsGap a g) ∧
    (∀ τ : Fin (d + 2) → K, Itinerary τ → HitsHulls L τ (H (τ 0))) ∧
    (∀ i, parent (L'.strand i) = L.strand i) ∧ L'.pos = L.pos ∧
    (∀ a c, L'.gap a c = L.gap (parent a) c) ∧
    ∀ i j, L.strand i = L.strand j →
      (L'.strand i = L'.strand j ↔ ∀ g ∈ H (L.strand i), L.pos i < g ↔ L.pos j < g)

/-- Claims 2–3 in Lemma D.34. L 1 is the uncrossed initial partition, L j the partition after
stage j for 2 ≤ j ≤ n. Strand labels may change at every stage. -/
def CuttingStages (n : ℕ) {K : ℕ → Type} (L : ∀ j, Strands A (K j) N) : Prop :=
  Uncrossed (L 1) ∧ ∀ d, 1 ≤ d → d < n → CutStage (L d) (L (d + 1)) d

/-- Claim 2 in Lemma D.34. A family of length ℓ ≤ n has fewer than 3ℓ + 2 returns. -/
def ShortReturns (L : Strands A K N) (n : ℕ) : Prop :=
  ∀ {d t : ℕ} (τ : Fin (d + 2) → K) (c : Fin t → Fin (d + 1) → C),
    d + 1 ≤ n → Itinerary τ → ParallelReturns L τ c → t < 3 * (d + 1) + 2

/-- Claim 3 in Lemma D.34. Γ has rows, gaps labelled by their strand and position,
and columns. Only actual gaps participate in the graph. -/
abbrev Vertex (R C K : Type) (N : ℕ) := R ⊕ (K × Fin (N + 1)) ⊕ C

/-- Claim 3 in Lemma D.34. A strand contains rows at odd positions and gaps at even
positions. A prefix cuts this ordered set anywhere, including at the ends. -/
def OnStrand (L : Strands A K N) (a : K) : Vertex R C K N → ℕ → Prop
  | .inl i, k => L.strand i = a ∧ k = 2 * (L.pos i).val + 1
  | .inr (.inl (b, g)), k => b = a ∧ L.IsGap a g ∧ k = 2 * g.val
  | .inr (.inr _), _ => False

/-- Claim 3 in Lemma D.34. Consecutive strand vertices and the incidences of columns
with contacts give all the edges of Γ restricted to 𝒯 and the columns. -/
def Γ (L : Strands A K N) (𝒯 : Set K) (x y : Vertex R C K N) : Prop :=
  ∃ a ∈ 𝒯,
    (∃ i j, OnStrand L a x i ∧ OnStrand L a y j ∧ i ≠ j ∧
      ∀ z k, OnStrand L a z k → ¬ (min i j < k ∧ k < max i j)) ∨
    ∃ c, L.Contact a c ∧
      let g : Vertex R C K N := .inr (.inl (a, L.gap a c))
      let v : Vertex R C K N := .inr (.inr c)
      (x = g ∧ y = v) ∨ (x = v ∧ y = g)

/-- Claim 3 in Lemma D.34. A set of vertices contains a path across the cut after
positions less than k if it connects a vertex of each side within the set. Disjoint
such sets give vertex-disjoint paths and conversely. -/
def AcrossCut (L : Strands A K N) (𝒯 : Set K) (a : K) (k : ℕ) (D : Set (Vertex R C K N)) :
    Prop :=
  ∃ x ∈ D, ∃ y ∈ D, (∃ i < k, OnStrand L a x i) ∧ (∃ j ≥ k, OnStrand L a y j) ∧
    Relation.ReflTransGen (fun u v ↦ u ∈ D ∧ v ∈ D ∧ Γ L 𝒯 u v) x y

/-- Section D.13. Integrate consecutive differences from the first site to obtain pᵢ,
and add xᵢ to obtain qᵢ. -/
def terminalValues [Fintype T] (P : PathData n S T) (x : Fin n → ZMod 2) (z : T → ZMod 2)
    (u : Terminal n) : ZMod 2 :=
  let diff := x ᵥ* P.A₀ + z ᵥ* P.YOut
  let p := ∑ j : Fin (n - 1), if j.val < u.1.val then diff j else 0
  p + if u.2 then x u.1 else 0

/-- Lemma D.36. The through partition pairs the bottom and top at every site. -/
def Through (part : Terminal n → Fin n) : Prop :=
  ∀ u v, part u = part v ↔ u.1 = v.1

/-- Lemma D.36. Equate all terminal values in each part. -/
def PartitionSystem [Fintype T] (P : PathData n S T) (part : Terminal n → Fin n)
    (x : Fin n → ZMod 2) (z : T → ZMod 2) : Prop :=
  ∀ u v, part u = part v → terminalValues P x z u = terminalValues P x z v

/-- Lemmas D.38 and D.42. A perfect matching is its fixed-point-free mate involution. -/
def PerfectMatching (ι : I → I) : Prop := Involutive ι ∧ ∀ i, ι i ≠ i

/-- Lemma D.38. Positions around p₁,…,pₙ,qₙ,…,q₁, starting at zero. -/
def cyclicIndex (u : Terminal n) : ℕ :=
  if u.2 then 2 * n - 1 - u.1.val else u.1.val

/-- Lemma D.38. The last terminal is followed by the first. -/
def Follows (u v : Terminal n) : Prop := (cyclicIndex u + 1) % (2 * n) = cyclicIndex v

/-- Lemma D.38. Count each of the 2n cyclic adjacencies at its initial terminal.
The image may have either orientation. -/
def brokenAdjacencies (ι : Terminal n → Terminal n) : Set (Terminal n) :=
  {u | ∃ v, Follows u v ∧ ¬ (Follows (ι u) (ι v) ∨ Follows (ι v) (ι u))}

/-- Lemma D.38. At z = 0 the space of equal values on matched terminals has
codimension at most a in the n-dimensional space of totals. -/
def MatchedCodimension [Fintype T] (P : PathData n S T) (ι : Terminal n → Terminal n)
    (a : ℕ) : Prop :=
  ∃ X : BinarySpace (Fin n), n - finrank (ZMod 2) X ≤ a ∧
    ∀ x, x ∈ X ↔ ∀ u, terminalValues P x 0 u = terminalValues P x 0 (ι u)

/-- Section D.14. The site and tie enumerations of an induced two-way infinite path.
Tie cⱼ is adjacent precisely to sites j and j + 1. -/
structure InducedPath (P : Data R C S T) where
  site : ℤ → R
  tie : ℤ → C
  sites : Injective site
  ties : Injective tie
  induced : ∀ i j, P.jump (site i) (tie j) = 1 ↔ i = j ∨ i = j + 1

variable {P : Data R C S T}

/-- Claim D.40. Rows of the finite segment [l,r], with the optional extra row r₀. -/
def segmentRows (L : InducedPath P) (l r : ℤ) (r₀ : Option R) : Finset R :=
  (Finset.Icc l r).image L.site ∪ r₀.toFinset

/-- Claim D.40. The ties with both endpoints in the segment and the outside column b. -/
def segmentCols (L : InducedPath P) (l r : ℤ) (b : C) : Finset C :=
  insert b ((Finset.Ico l r).image L.tie)

/-- Claim D.40. Use the same bottom ends as on an admissible path, with the extra
row included in the totals and its bottom end set to zero. -/
def SegmentBottom [Fintype T] (L : InducedPath P) (l r : ℤ) (r₀ : Option R)
    (p : BottomEnds (segmentRows L l r r₀) T) : Prop :=
  ∀ x z, (∀ i, (i : ↥(segmentRows L l r r₀)).val = L.site l → p (x, z) i = 0) ∧
    (∀ i, some i.val = r₀ → p (x, z) i = 0) ∧
    ∀ j ∈ Finset.Ico l r, ∀ i i', i.val = L.site j → i'.val = L.site (j + 1) →
      p (x, z) i + p (x, z) i' =
        (x ᵥ* P.A₀.submatrix Subtype.val id + z ᵥ* P.YOut) (L.tie j)

/-- Claim D.40. An exchange works on every containing segment. Its operations have no
tests and hold every site outside I₀. They restore the extra value and reverse the two
specified signals identically in the initial potentials and parameters. -/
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

/-- Lemma D.41. Index the sites and ties of one path consecutively along ℤ, with
rows at even indices. The origin and direction are free. -/
def ConsecutiveIndex (u v : ℤ → ℤ) : Prop :=
  (∀ j, Even (u j) ∧ Odd (v j)) ∧
    ((∀ j, v j = u j + 1 ∧ u (j + 1) = v j + 1) ∨
     (∀ j, v j = u j - 1 ∧ u (j + 1) = v j - 1))

/-- Section D.16. A reading specifies a site and the earlier (false) or later (true)
occurrence. -/
abbrev Reading (n : ℕ) := Fin n × Bool

/-- Lemma D.42. The rows of the reading array are A⁰ᵢ and A¹ᵢ for each site i. -/
def readingArray (P : PathData n S T) : Matrix (Reading n) (Fin (n - 1)) (ZMod 2) :=
  Matrix.of fun u j ↦ if u.2 then P.A₁ u.1 j else P.A₀ u.1 j

/-- Lemma D.42. An unordered pair of successive sites with the same reading bit. -/
def NeighborReadings (u v : Reading n) : Prop :=
  u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)

/-- Lemma D.42. Count an unordered pair only at its smaller site. -/
def brokenReadings (ι : Reading n → Reading n) : Set (Reading n) :=
  {u | ∃ v, u.1 < v.1 ∧ NeighborReadings u v ∧ ¬ NeighborReadings (ι u) (ι v)}

/-- Lemma D.42. The row sum of u and its mate. -/
def pairSum (P : PathData n S T) (ι : Reading n → Reading n) (u : Reading n) :=
  (readingArray P).row u + (readingArray P).row (ι u)

section Proposals

variable {P : PathData n S T}

/-- Lemma D.42, Step 1. The two consecutive readings of a site make one segment
(T1). Distinct sites on the same strand are nonconsecutive (T2). -/
def ReadingStrands (L : Strands (readingArray P) K N) : Prop :=
  Uncrossed L ∧
  (∀ i, L.strand (i, false) = L.strand (i, true) ∧
    ∀ u, L.strand u = L.strand (i, false) →
      ¬ (min (L.pos (i, false)) (L.pos (i, true)) < L.pos u ∧
        L.pos u < max (L.pos (i, false)) (L.pos (i, true)))) ∧
  ∀ u v, L.strand u = L.strand v → u.1.val + 1 ≠ v.1.val

/-- Lemma D.42, Step 2. A facing reading is the consecutive row across an outer gap.
The other neighbor within the segment has the same site and is excluded. -/
def Facing (L : Strands (readingArray P) K N) (u v : Reading n) : Prop :=
  u.1 ≠ v.1 ∧ L.strand u = L.strand v ∧
    ∀ w, L.strand w = L.strand u →
      ¬ (min (L.pos u) (L.pos v) < L.pos w ∧ L.pos w < max (L.pos u) (L.pos v))

/-- Lemma D.42, Step 2. The ties that change at the gap from u to v. -/
def differing (P : PathData n S T) (u v : Reading n) :=
  {c | readingArray P u c ≠ readingArray P v c}

/-- Lemma D.42, rule (R1). A finite run has length two exactly when each tie in
it has a unique neighboring tie in the differing set. -/
def RunsOfTwo (D : Set (Fin (n - 1))) : Prop :=
  ∀ c ∈ D, ∃! c' : Fin (n - 1), c' ∈ D ∧ Nat.dist c.val c'.val = 1

/-- Lemma D.42, rule (R1). The two ties on the sides of a candidate both differ. -/
def candidates (D : Set (Fin (n - 1))) : Set (Fin n) :=
  {j | (∃ c ∈ D, c.val + 1 = j.val) ∧ ∃ c ∈ D, c.val = j.val}

/-- Lemma D.42, rule (R2). True keeps the strand order and false reverses it. -/
def Before (forward : Bool) (x y : Fin (N + 1)) : Prop := if forward then x < y else y < x

/-- Lemma D.42, rule (R2). Orient T from u to v, choosing either allowable orientation
on each candidate strand. An earlier contact on T cannot be later on that strand. -/
def Oriented (L : Strands (readingArray P) K N) (u v : Reading n) (f : K → Bool) : Prop :=
  let a := L.strand u
  Before (f a) (L.pos u) (L.pos v) ∧
    ∀ j ∈ candidates (differing P u v),
      let b := L.strand (j, false)
      let common := {c | L.Contact a c ∧ L.Contact b c}
      ∀ c ∈ common, ∀ c' ∈ common, Before (f a) (L.gap a c) (L.gap a c') →
        ¬ Before (f b) (L.gap b c') (L.gap b c)

/-- Lemma D.42, rule (R2). For j ≺ j', tie cⱼ' changes on T(j), is not an own tie
of j, and takes its initial value on j's segment in the chosen orientation. -/
def Precedes (L : Strands (readingArray P) K N) (f : K → Bool) (j j' : Fin n) : Prop :=
  let a := L.strand (j, false)
  j ≠ j' ∧ ∃ c : Fin (n - 1), c.val = j'.val ∧ L.Contact a c ∧
    c.val ≠ j.val ∧ c.val + 1 ≠ j.val ∧
    ∃ w, L.strand w = a ∧
      (∀ w', L.strand w' = a → ¬ Before (f a) (L.pos w') (L.pos w)) ∧
      ∀ bit, readingArray P (j, bit) c = readingArray P w c

/-- Lemma D.42, rules (R1)–(R3). For a facing pair and fixed orientations, failure
of a requirement gives no proposal. Otherwise take the facing reading if there are no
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

/-- Lemma D.42, Step 2. Each reading with an outward gap uses the rule with an
allowable orientation. Readings without such a gap have no proposal. -/
def Proposals (L : Strands (readingArray P) K N) (F : Reading n → Option (Reading n)) : Prop :=
  ∀ u, ((¬ ∃ v, Facing L u v) ∧ F u = none) ∨
    ∃ v, Facing L u v ∧ ∃ f, Oriented L u v f ∧ ProposalAt L u v f (F u)

/-- Lemma D.42, Step 2. A reading in a mutual pair proposes its mate and conversely. -/
def Mutual (F : Reading n → Option (Reading n)) (u : Reading n) : Prop :=
  ∃ v, F u = some v ∧ F v = some u

/-- Lemma D.42, Step 2. Match the mutual pairs and pair off all remaining readings. -/
def Completes (F : Reading n → Option (Reading n)) (ι : Reading n → Reading n) : Prop :=
  PerfectMatching ι ∧ ∀ u, Mutual F u → F u = some (ι u)

/-- Lemma D.42, claim (C3). Count failures among successive pairs whose two readings
both belong to mutual pairs. -/
def brokenMutual (F : Reading n → Option (Reading n)) (ι : Reading n → Reading n) :=
  {u | Mutual F u ∧ ∃ v, Mutual F v ∧ u.1 < v.1 ∧ NeighborReadings u v ∧
    ¬ NeighborReadings (ι u) (ι v)}

end Proposals

/-! ## Converting chart data to the border representation -/

open Shared

/-- The chart convention in which the output border is stored column by column. -/
def asChart (B : ChartData R C S T) : Border.Chart R C S T :=
  ⟨B.A, B.YIn, B.YOutᵀ⟩

theorem validChart (B : ChartData R C S T) (good : NonzeroResponses B) :
    Border.valid (asChart B) := by
  intro I J _ _ i j hi hj
  exact good i j hi hj

theorem widthChart [Fintype R] [Fintype C] (B : ChartData R C S T) :
    pathWidth (identityRowSpace B.A) = Binary.linearWidth (Border.normalized (asChart B)) := by
  have eq : Border.normalized (asChart B) = identityRowSpace B.A := by
    unfold Border.normalized PairRepair.display
    rw [Submodule.comap_top, top_inf_eq]
    rfl
  rw [eq]
  simp only [pathWidth, Binary.linearWidth, Binary.LinearAtMost, conn_eq]

def asBand (L : Blocks p q S T) : Border.Band (Fin p) (Fin q) S T :=
  ⟨⟨L.B₀, L.YIn, L.YOutᵀ⟩, L.Bplus, L.Bminus⟩

theorem recurringBlocks (B : ChartData R C S T) (L : Blocks p q S T)
    (rows : Fin t → Fin p → R) (cols : Fin t → Fin q → C)
    (family : Homogeneous B L rows cols) :
    Track.recurring (asChart B) (asBand L) rows cols := by
  unfold Track.recurring Border.pick Border.tile
  congr 1
  · exact family.2.2.1
  · exact family.2.2.2.1
  · exact congrArg Matrix.transpose family.2.2.2.2

def asTimed (P : Data R C S T) : Timed.Data R C S T :=
  ⟨P.A₀, P.jump, P.YIn, P.YOutᵀ⟩

theorem admissibleTimed_iff (P : Data R C S T) :
    Admissible P ↔ Timed.admissible (asTimed P) := by
  have eq {I J : Type} (i : I → R) (j : J → C) (x : I → ℤ) (y : J → ℤ) :
      Timed.table (asTimed P) i j x y = asChart (P.array i j x y) := by
    unfold Timed.table asChart
    congr 1
    funext a b
    simp [Timed.reading, asTimed, Data.array, Data.A₁]
  constructor
  · intro good I J _ _ i j x y
    rw [eq]
    exact validChart _ (good i j x y)
  · intro good I J _ _ i j x y
    have valid : Border.valid (asChart (P.array i j x y)) := by
      rw [← eq]
      exact good i j x y
    intro U V _ _ u v iu iv
    exact valid u v iu iv

theorem admissibleTimed (P : Data R C S T) (good : Admissible P) :
    Timed.admissible (asTimed P) :=
  (admissibleTimed_iff P).mp good

theorem countReadings {r : ℕ} (hn : n ≤ r) (D : Set (Reading n)) :
    D.ncard ≤ 2 * r := by
  apply (Set.ncard_le_card D).trans
  simp only [Reading, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  omega

def asPlan (B : ChartData R C S T) (L : Strands B.A K N) :
    Track.Plan (asChart B) K N :=
  ⟨L.strand, L.pos, L.gap, L.initial, L.distinct, L.values⟩

theorem parallelFamily (B : ChartData R C S T) (L : Strands B.A K N)
    (τ : Fin (d + 2) → K) (c : Fin t → Fin (d + 1) → C) (par : ParallelReturns L τ c) :
    ∃ b, Packet.Family (asPlan B L) τ c b := by
  obtain ⟨visit, sep, first, last, cross, spans⟩ := par
  rcases cross with cross | cross
  · exact ⟨true, visit, sep, first, last, cross, spans⟩
  · exact ⟨false, visit, sep, first, last, cross, spans⟩

theorem ofFamily (B : ChartData R C S T) (L : Strands B.A K N)
    (τ : Fin (d + 2) → K) (c : Fin t → Fin (d + 1) → C) (b : Bool)
    (par : Packet.Family (asPlan B L) τ c b) : ParallelReturns L τ c := by
  refine ⟨par.visit, par.separate, par.first, par.last, ?_, par.spans⟩
  cases b
  · exact Or.inr par.cross
  · exact Or.inl par.cross

theorem firstStage (B : ChartData R C S T) (L : Strands B.A K N) :
    Packet.restrained (asPlan B L) 1 := by
  intro d t small τ c b loop par
  have hd : d = 0 := by omega
  subst d
  by_contra! many
  have ht : 0 < t := by unfold Packet.count at many; omega
  let a : Fin t := ⟨0, ht⟩
  have same : Packet.start (asPlan B L) τ c a = Packet.finish (asPlan B L) τ c a := by
    unfold Packet.start Packet.finish
    rw [loop.1]
    rfl
  have cross := par.cross a a
  rw [same] at cross
  cases b <;> simp at cross

end UniqueMinor
end GroupOptimization.DeltaModularIP
end
