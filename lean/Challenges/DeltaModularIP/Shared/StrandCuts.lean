module

public import Challenges.DeltaModularIP.Shared.Charts

/-! # Uncrossed strands and simultaneous cuts (Appendices D.11–D.12) -/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.UniqueMinor

open Function Matrix Module
open scoped Classical

variable {R C S T J K : Type} {d p q t N : ℕ}

/-- Section D.11 (Strands). A jump edge joins roles whose two cross blocks disagree. -/
def Blocks.JumpEdge (B : Blocks p q S T) (i : Fin p) (j : Fin q) : Prop :=
  B.Bplus i j ≠ B.Bminus i j

/-- Section D.11 (Strands). Assign each row a strand and a position. Unused positions and
empty strands are allowed. A column has value `initial` before its threshold `gap` and the
opposite bit from that threshold onward. A threshold of zero gives the opposite bit on
every row, so `initial` need not be the first occupied row's value. A threshold beyond the
last occupied position gives the constant value `initial`. -/
structure Strands (A : Matrix R C (ZMod 2)) (K : Type) (N : ℕ) where
  strand : R → K
  pos : R → Fin (N + 1)
  gap : K → C → Fin (N + 1)
  initial : K → C → ZMod 2
  distinct : ∀ i j, strand i = strand j → pos i = pos j → i = j
  values : ∀ a i c, strand i = a → (A i c = initial a c ↔ pos i < gap a c)

variable {A : Matrix R C (ZMod 2)}

/-- Section D.11 (Strands). A threshold is a contact precisely when rows lie on both sides. -/
def Strands.Contact (L : Strands A K N) (a : K) (c : C) : Prop :=
  (∃ i, L.strand i = a ∧ L.pos i < L.gap a c) ∧ ∃ i, L.strand i = a ∧ L.gap a c ≤ L.pos i

/-- Section D.11 (Strands). An actual gap is indexed by one plus the position just before it. -/
def Strands.IsGap (L : Strands A K N) (a : K) (g : Fin (N + 1)) : Prop :=
  (∃ i, L.strand i = a ∧ (L.pos i).val + 1 = g.val) ∧ ∃ j, L.strand j = a ∧ g ≤ L.pos j

/-- Section D.11 (Strands). On each pair of strands the common contacts weakly agree or weakly
reverse. We require the canonical numbering only for thresholds giving contacts. -/
def Uncrossed (L : Strands A K N) : Prop :=
  (∀ a c, L.Contact a c → ∃ i, L.strand i = a ∧ (L.pos i).val + 1 = (L.gap a c).val) ∧
  ∀ a b,
    let common := {c | L.Contact a c ∧ L.Contact b c}
    (∀ i ∈ common, ∀ j ∈ common, L.gap a i < L.gap a j → L.gap b i ≤ L.gap b j) ∨
    (∀ i ∈ common, ∀ j ∈ common, L.gap a i < L.gap a j → L.gap b j ≤ L.gap b i)

/-- Lemma D.33 (Uncrossed strands). A common bound k on the number of uncrossed strands needed
for all finite charts of border bound h. Step 1 of Lemma D.42 uses twice this bound. -/
def StrandBound (h k : ℕ) : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
    (B : ChartData R C S T), BorderedChart h B →
    ∃ (K : Type) (_ : Fintype K) (N : ℕ) (L : Strands B.A K N),
      Fintype.card K ≤ k ∧ Uncrossed L

/-- Lemma D.34 (∗). In every homogeneous family of at least m pairs, connected row roles have
jump-graph distance less than 2n − 2. Each step through a common column uses two jump edges. -/
def ShortJumps (B : ChartData R C S T) (n m : ℕ) : Prop :=
  ∀ {p q t : ℕ} (L : Blocks p q S T) (rows : Fin t → Fin p → R) (cols : Fin t → Fin q → C),
    m ≤ t → Homogeneous B L rows cols →
    let step := fun i j ↦ ∃ c, L.JumpEdge i c ∧ L.JumpEdge j c
    ∀ i j, Relation.ReflTransGen step i j →
      ∃ d : ℕ, 2 * d < 2 * n - 2 ∧ ∃ u : Fin (d + 1) → Fin p,
        u 0 = i ∧ u (Fin.last d) = j ∧ ∀ k : Fin d, step (u k.castSucc) (u k.succ)

/-- Section D.12 (Long homogeneous jump paths). A length d + 1 itinerary visits d distinct
intermediate strands and returns to the starting strand, recorded again in the last position. -/
def Itinerary (τ : Fin (d + 2) → K) : Prop :=
  1 ≤ d ∧ τ 0 = τ (Fin.last (d + 1)) ∧ Injective (fun i : Fin (d + 1) ↦ τ i.castSucc)

/-- Section D.12 (Long homogeneous jump paths). For each return record the two extreme contacts
on the initial strand. -/
def returnEnds (L : Strands A K N) (τ : Fin (d + 2) → K) (c : Fin (d + 1) → C) :=
  (L.gap (τ 0) (c 0), L.gap (τ (Fin.last (d + 1))) (c (Fin.last d)))

/-- Section D.12 (Long homogeneous jump paths). Parallel returns use disjoint sets of columns. A
single cut separates all starts from all ends, and the closed spans at each intermediate strand
are disjoint. -/
def ParallelReturns (L : Strands A K N) (τ : Fin (d + 2) → K) (c : Fin t → Fin (d + 1) → C) :
    Prop :=
  let start := fun a ↦ (returnEnds L τ (c a)).1
  let finish := fun a ↦ (returnEnds L τ (c a)).2
  (∀ i a, L.Contact (τ i.castSucc) (c a i) ∧ L.Contact (τ i.succ) (c a i)) ∧
  (∀ a b, a ≠ b → ∀ i j, c a i ≠ c b j) ∧ Injective start ∧ Injective finish ∧
  ((∀ a b, start a < finish b) ∨ (∀ a b, finish b < start a)) ∧
  -- At intermediate strand τᵢ₊₁, i.succ.castSucc indexes the strand in the full itinerary.
  -- The incoming column has zero-based index i.castSucc, the outgoing one i.succ.
  ∀ i : Fin d,
    let x := fun a ↦ L.gap (τ i.succ.castSucc) (c a i.castSucc)
    let y := fun a ↦ L.gap (τ i.succ.castSucc) (c a i.succ)
    ∀ a b, a ≠ b →
      max (x a) (y a) < min (x b) (y b) ∨ max (x b) (y b) < min (x a) (y a)

/-- Lemma D.34, Claim 1 (Cutting one itinerary). Cutting a gap in the closed hull prevents a
single piece from retaining all the starts and ends of the packet. -/
def HitsHulls (L : Strands A K N) (τ : Fin (d + 2) → K) (H : Set (Fin (N + 1))) : Prop :=
  ∀ {t : ℕ} (c : Fin t → Fin (d + 1) → C), ParallelReturns L τ c → 3 * (d + 1) + 2 ≤ t →
    let ends := fun a ↦ returnEnds L τ (c a)
    ∃ g ∈ H, (∃ a, min (ends a).1 (ends a).2 ≤ g) ∧ (∃ a, g ≤ max (ends a).1 (ends a).2)

/-- Lemma D.34, Claim 2 (Cutting in stages). A stage cuts all strands simultaneously. Each new
strand inherits its order and thresholds, and precisely rows on the same side of all cuts stay
together. Every itinerary of length d + 1 has its packets cut as in Claim 1. -/
def CutStage (L : Strands A K N) (L' : Strands A J N) (d : ℕ) : Prop :=
  ∃ (H : K → Set (Fin (N + 1))) (parent : J → K),
    (∀ a, ∀ g ∈ H a, L.IsGap a g) ∧
    (∀ τ : Fin (d + 2) → K, Itinerary τ → HitsHulls L τ (H (τ 0))) ∧
    (∀ i, parent (L'.strand i) = L.strand i) ∧ L'.pos = L.pos ∧
    (∀ a c, L'.gap a c = L.gap (parent a) c) ∧
    ∀ i j, L.strand i = L.strand j →
      (L'.strand i = L'.strand j ↔ ∀ g ∈ H (L.strand i), L.pos i < g ↔ L.pos j < g)

/-- Lemma D.34 (Long jump paths), Claims 2–3. Start with the uncrossed partition L 1.
For 2 ≤ j ≤ n, L j results from cutting all length-j itineraries in L (j − 1).
The index d in `CutStage` counts the j − 1 intermediate strands. Labels may change. -/
def CuttingStages (n : ℕ) {K : ℕ → Type} (L : ∀ j, Strands A (K j) N) : Prop :=
  Uncrossed (L 1) ∧ ∀ d, 1 ≤ d → d < n → CutStage (L d) (L (d + 1)) d

/-- Lemma D.34, Claim 2 (Cutting in stages). A parallel family of length ℓ ≤ n has fewer than
3ℓ + 2 returns. -/
def ShortReturns (L : Strands A K N) (n : ℕ) : Prop :=
  ∀ {d t : ℕ} (τ : Fin (d + 2) → K) (c : Fin t → Fin (d + 1) → C),
    d + 1 ≤ n → Itinerary τ → ParallelReturns L τ c → t < 3 * (d + 1) + 2

/-- Lemma D.34, Claim 3 (Paths across a strand cut). Γ has rows, gaps labelled by their strand
and position, and columns. Only actual gaps participate in the graph. -/
abbrev Vertex (R C K : Type) (N : ℕ) := R ⊕ (K × Fin (N + 1)) ⊕ C

/-- Lemma D.34, Claim 3 (Paths across a strand cut). A strand contains rows at odd positions
and gaps at even positions. A prefix cuts this ordered set anywhere, including at the ends. -/
def OnStrand (L : Strands A K N) (a : K) : Vertex R C K N → ℕ → Prop
  | .inl i, k => L.strand i = a ∧ k = 2 * (L.pos i).val + 1
  | .inr (.inl (b, g)), k => b = a ∧ L.IsGap a g ∧ k = 2 * g.val
  | .inr (.inr _), _ => False

/-- Lemma D.34, Claim 3 (Paths across a strand cut). Consecutive strand vertices and the
incidences of columns with contacts give all the edges of Γ restricted to 𝒯 and the columns. -/
def Γ (L : Strands A K N) (𝒯 : Set K) (x y : Vertex R C K N) : Prop :=
  ∃ a ∈ 𝒯,
    (∃ i j, OnStrand L a x i ∧ OnStrand L a y j ∧ i ≠ j ∧
      ∀ z k, OnStrand L a z k → ¬ (min i j < k ∧ k < max i j)) ∨
    ∃ c, L.Contact a c ∧
      let g : Vertex R C K N := .inr (.inl (a, L.gap a c))
      let v : Vertex R C K N := .inr (.inr c)
      (x = g ∧ y = v) ∨ (x = v ∧ y = g)

/-- Lemma D.34, Claim 3 (Paths across a strand cut). A set of vertices contains a path across
the cut after positions less than k if it connects a vertex of each side within the set.
Disjoint such sets give vertex-disjoint paths and conversely. -/
def AcrossCut (L : Strands A K N) (𝒯 : Set K) (a : K) (k : ℕ) (D : Set (Vertex R C K N)) :
    Prop :=
  ∃ x ∈ D, ∃ y ∈ D, (∃ i < k, OnStrand L a x i) ∧ (∃ j ≥ k, OnStrand L a y j) ∧
    Relation.ReflTransGen (fun u v ↦ u ∈ D ∧ v ∈ D ∧ Γ L 𝒯 u v) x y

end GroupOptimization.DeltaModularIP.UniqueMinor
