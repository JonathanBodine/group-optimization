module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.DeltaModularIP.Shared.Flows

/-!
# Appendix L. Cutwidth of signed graphs with few words and few unbalanced cycles

The vertices and edges of H are separate finite types. In Lemmas L.2–L.7, H' denotes H⁺
and C is a connected component with at least one edge. Tour positions are numbered from
zero. As in the paper, e i enters position i, so e 0 is the closing edge.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

namespace Cutwidth

export SignedCycles (Loopless)

/-- Section L.1. An alternating closed trail with vertices v and departure signs d.
The cover arc from i to the next position leaves with d i and arrives with the negative
of the next departure sign. The edge embedding forbids repeated edges. -/
structure AlternatingClosedTrail (H : SignedGraph V E) where
  n : ℕ
  positive : 0 < n
  v : Fin n → V
  e : Fin n ↪ E
  d : Fin n → ℤˣ
  step : ∀ i, let j := SignedGraph.next i
              H.CoverArc (e j) (v i, d i) (v j, d j)

/-- Lemma L.1. The old edges of H⁺ keep their endpoints and both end signs.
The right summands index the r new vertices and s new edges. -/
def Extends {r s : ℕ} (H : SignedGraph V E) (H' : SignedGraph (V ⊕ Fin r) (E ⊕ Fin s)) : Prop :=
  ∀ e, H'.left (.inl e) = .inl (H.left e) ∧ H'.right (.inl e) = .inl (H.right e) ∧
    H'.ε (.inl e) = H.ε e ∧ H'.ε' (.inl e) = H.ε' e

/-- Lemma L.1. The bound a⁺ on pairwise edge-disjoint words of H⁺. -/
def aPlus (a b : ℕ) : ℕ := max 1 (a + b)

/-- Lemma L.1. The bound q⁺ on vertex-disjoint unbalanced cycles of H⁺. -/
def qPlus (q b : ℕ) : ℕ := q + b

/-- Lemma L.1. The properties of H⁺ used throughout the rest of Appendix L. -/
structure BalancedEnds [Fintype E] [DecidableEq V] (H' : SignedGraph V E) (a q b : ℕ) : Prop where
  loopless : Loopless H'
  zero : ∀ v, imbalance H' v = 0
  words : WordPackingAtMost H' (aPlus a b)
  cycles : H'.PackingAtMost (qPlus q b)

/-- Lemma L.2. The edge set of the component C, retaining all parallel copies. -/
def componentEdges (H : SignedGraph V E) (C : (underlying H).ConnectedComponent) : Set E :=
  {e | H.left e ∈ C.supp ∧ H.right e ∈ C.supp}

/-- Lemma L.2. An alternating Euler tour visits the vertices of C and traverses
precisely the edges of C, each once. -/
structure EulerTour (H : SignedGraph V E) (C : (underlying H).ConnectedComponent)
    extends AlternatingClosedTrail H where
  vertices : Set.range v = C.supp
  edges : Set.range e = componentEdges H C

variable {H' : SignedGraph V E} {C : (underlying H').ConnectedComponent} (τ : EulerTour H' C)

/-- Section L.2. The internal edges of an interval of positions. The strict inequality
excludes the closing edge even for the full interval. -/
def internalEdges (I : Set (Fin τ.n)) : Set E :=
  {e | ∃ i ∈ I, SignedGraph.next i ∈ I ∧ i < SignedGraph.next i ∧
    e = τ.e (SignedGraph.next i)}

/-- Section L.2. A witness consists of one or two disjoint nonempty intervals whose
internal edges contain a word or an unbalanced cycle. J is empty for one interval. -/
def Witness [DecidableEq V] (X : Set (Fin τ.n)) : Prop :=
  ∃ I J : Set (Fin τ.n), I.Nonempty ∧ I.OrdConnected ∧ J.OrdConnected ∧ Disjoint I J ∧
    X = I ∪ J ∧
    let F := internalEdges τ I ∪ internalEdges τ J
    (∃ W, H'.Word W ∧ (W : Set E) ⊆ F) ∨
      (∃ Z : H'.Cycle, Z.Unbalanced ∧ Set.range Z.edge ⊆ F)

/-- Section L.2. A contact from S to T consists of distinct positions of the same vertex. -/
def Contact (S T : Set (Fin τ.n)) (x y : Fin τ.n) : Prop :=
  x ∈ S ∧ y ∈ T ∧ x ≠ y ∧ τ.v x = τ.v y

/-- Lemma L.3. The strict bound c_wit, including the 17-colour Ramsey bound. -/
def cWit (a q b : ℕ) : ℕ :=
  let l := max (qPlus q b + 1) (4 * (aPlus a b + 1))
  let cRam := 18 ^ (17 * l + 1)
  aPlus a b + cRam

/-- Section L.3. The tracks partition the positions into vertex-simple intervals. -/
def Tracks (𝓣 : Finset (Set (Fin τ.n))) : Prop :=
  (∀ T ∈ 𝓣, T.Nonempty ∧ T.OrdConnected ∧ Set.InjOn τ.v T) ∧
  (𝓣 : Set (Set (Fin τ.n))).Pairwise Disjoint ∧ ∀ x, ∃ T ∈ 𝓣, x ∈ T

/-- Section L.3. The first tracks are the singleton stabbing points and the maximal
runs between them. The set R hits every repetition interval. Each selected r ends a
repetition interval missed by every earlier point, which forces the greedy choice. -/
def InitialTracks (𝓣 : Finset (Set (Fin τ.n))) : Prop :=
  Tracks τ 𝓣 ∧ ∃ R : Set (Fin τ.n),
    (∀ i j, i < j → τ.v i = τ.v j → (Set.Icc i j ∩ R).Nonempty) ∧
    (∀ r ∈ R, ∃ i, i < r ∧ τ.v i = τ.v r ∧ Disjoint (Set.Ico i r) R) ∧
    (∀ r ∈ R, {r} ∈ 𝓣) ∧
    ∀ x y, Disjoint (Set.uIcc x y) R → ∃ T ∈ 𝓣, x ∈ T ∧ y ∈ T

/-- Section L.3. Cutting the old tracks further into consecutive pieces. -/
def Refines (𝓣' 𝓣 : Finset (Set (Fin τ.n))) : Prop :=
  Tracks τ 𝓣' ∧ ∀ T' ∈ 𝓣', ∃ T ∈ 𝓣, T' ⊆ T

/-- Section L.3. A track is read in increasing order for orientation +1 and in
decreasing order for orientation −1. -/
def Before {n : ℕ} (o : ℤˣ) (x y : Fin n) : Prop := if o = 1 then x < y else y < x

/-- Section L.3. Compatible orientations agree on the oriented departure signs
and the relative order of all contacts. -/
def Compatible (S T : Set (Fin τ.n)) (oS oT : ℤˣ) : Prop :=
  (∀ x y, Contact τ S T x y → oS * τ.d x = oT * τ.d y) ∧
  ∀ x y x' y', Contact τ S T x y → Contact τ S T x' y' → (Before oS x x' ↔ Before oT y y')

/-- Lemma L.4. An offending pair has mixed sign comparisons, reversed order with
equal signs, or preserved order with unequal signs. -/
def OffendingPair (S T : Set (Fin τ.n)) (s₁ t₁ s₂ t₂ : Fin τ.n) : Prop :=
  Contact τ S T s₁ t₁ ∧ Contact τ S T s₂ t₂ ∧ s₁ < s₂ ∧
    (¬ (τ.d s₁ = τ.d t₁ ↔ τ.d s₂ = τ.d t₂) ∨
     (τ.d s₁ = τ.d t₁ ∧ τ.d s₂ = τ.d t₂ ∧ t₂ < t₁) ∨
     (τ.d s₁ ≠ τ.d t₁ ∧ τ.d s₂ ≠ τ.d t₂ ∧ t₁ < t₂))

/-- Lemma L.4(ii). The bound on the number of tracks after cutting at offending pairs. -/
def k₁ (a q b : ℕ) : ℕ :=
  let k := 2 * cWit a q b + 1
  k + 16 * cWit a q b * Nat.choose k 2

/-- Lemma L.4(ii). No two tracks have an offending pair, and either orientation of
one extends compatibly to each other track in contact with it. -/
def Orderly (𝓣 : Finset (Set (Fin τ.n))) : Prop :=
  ∀ S ∈ 𝓣, ∀ T ∈ 𝓣, S ≠ T →
    (∀ s₁ t₁ s₂ t₂, ¬ OffendingPair τ S T s₁ t₁ s₂ t₂) ∧
    (∀ oS, (∃ x y, Contact τ S T x y) → ∃ oT, Compatible τ S T oS oT)

/-- Section L.4. A chain on j + 1 tracks has one contact per link. At occurrence i,
arrival and departure delimit the span. At the first and last occurrence the single
contact position serves as both. Link i goes from occurrence i to occurrence i + 1. -/
structure Chain {j : ℕ} (T : Fin (j + 1) → Set (Fin τ.n)) where
  arrival : Fin (j + 1) → Fin τ.n
  departure : Fin (j + 1) → Fin τ.n
  first : arrival 0 = departure 0
  last : departure (Fin.last j) = arrival (Fin.last j)
  distinct : ∀ i : Fin j, T i.castSucc ≠ T i.succ
  link : ∀ i : Fin j, Contact τ (T i.castSucc) (T i.succ) (departure i.castSucc) (arrival i.succ)

variable {τ} {j r : ℕ} {T : Fin (j + 1) → Set (Fin τ.n)}

/-- Section L.4. Span on the i-th occurrence of a track in the list. -/
def Chain.span (ζ : Chain τ T) (i : Fin (j + 1)) : Set (Fin τ.n) :=
  Set.uIcc (ζ.arrival i) (ζ.departure i)

/-- Section L.4. Distinct parallel chains have disjoint spans at each occurrence. -/
def Parallel (ζ : Fin r → Chain τ T) : Prop :=
  ∀ i, Pairwise fun u v ↦ Disjoint ((ζ u).span i) ((ζ v).span i)

/-- Lemma L.5. Number of distinct tracks in the list. -/
def cList (a b : ℕ) : ℕ := 2 * aPlus a b + 1

/-- Lemma L.5. Number of parallel chains excluded on this list. -/
def cCh (a b : ℕ) : ℕ := Nat.choose (cList a b) 2 + 2

/-- Section L.4. A cut splits a track between consecutive positions into a nonempty
prefix and a nonempty suffix. -/
def Cut {n : ℕ} (S L R : Set (Fin n)) : Prop :=
  L.Nonempty ∧ R.Nonempty ∧ S = L ∪ R ∧ ∀ x ∈ L, ∀ y ∈ R, x < y

/-- Lemma L.6. The list of a return repeats only the first track, at the end.
Parallelism on the two singleton endpoint spans says that starts are distinct and
finishes are distinct. A common cut separates all starts from all finishes. -/
def ParallelReturns (ζ : Fin r → Chain τ T) : Prop :=
  2 ≤ j ∧ T 0 = T (Fin.last j) ∧ Function.Injective (fun i : Fin j ↦ T i.castSucc) ∧
    Parallel ζ ∧ ∃ L R, Cut (T 0) L R ∧
      ((∀ u, (ζ u).departure 0 ∈ L ∧ (ζ u).arrival (Fin.last j) ∈ R) ∨
       (∀ u, (ζ u).departure 0 ∈ R ∧ (ζ u).arrival (Fin.last j) ∈ L))

/-- Lemma L.6. The strict bound c_ret for parallel returns. -/
def cRet (a b : ℕ) : ℕ := cCh a b + 3 * cList a b + 2

/-- Lemma L.6. The computable bound c_tr starts at k₁ and applies the paper's
recursion for j = 2, …, c_list − 1 in that order. -/
def cTr (a q b : ℕ) : ℕ :=
  (List.range' 2 (cList a b - 2)).foldl (fun k j ↦ k + 2 * aPlus a b * k ^ j) (k₁ a q b)

variable (τ)

/-- Lemma L.6. On every list drawn from these tracks, every family of parallel
returns has fewer than c_ret members. -/
def FewParallelReturns (𝓣 : Finset (Set (Fin τ.n))) (a b : ℕ) : Prop :=
  ∀ (j r : ℕ) (T : Fin (j + 1) → Set (Fin τ.n)), (∀ i, T i ∈ 𝓣) →
    ∀ ζ : Fin r → Chain τ T, ParallelReturns ζ → r < cRet a b

/-- Section L.5. Positions on the selected tracks, retaining the tour's linear order. -/
def positions {n : ℕ} (𝓣 : Finset (Set (Fin n))) : Set (Fin n) := ⋃ T ∈ 𝓣, T

/-- Section L.5. In Ĥ[𝓣] the left summand consists of the selected positions and
the right summand consists of all vertices of the component. The undirected edges
join consecutive positions of one track or a position to the vertex occupying it.
For a selected position i, i.val is its tour position and i.val.val its natural index.
SimpleGraph.fromRel supplies the reverse adjacencies. -/
def layoutGraph (𝓣 : Finset (Set (Fin τ.n))) : SimpleGraph (↥(positions 𝓣) ⊕ ↥C.supp) :=
  SimpleGraph.fromRel fun
    | .inl i, .inl j => i.val.val + 1 = j.val.val ∧ ∃ T ∈ 𝓣, i.val ∈ T ∧ j.val ∈ T
    | .inl i, .inr v => τ.v i.val = v.val
    | _, _ => False

/-- Lemma L.7. A path in Ĥ[𝓣] joining a position in the prefix to one in the suffix. -/
structure PathAcross (𝓣 : Finset (Set (Fin τ.n))) (L R : Set (Fin τ.n)) where
  start : ↥(positions 𝓣)
  finish : ↥(positions 𝓣)
  left : start.val ∈ L
  right : finish.val ∈ R
  path : (layoutGraph τ 𝓣).Path (.inl start) (.inl finish)

/-- Lemma L.7. The bound hₖ on disjoint paths when k tracks are selected. -/
def h (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ (k + 1) * (1 + h a b k) ^ (k + 1) * (k + 2) ^ (k + 2) * cRet a b

end Cutwidth

open Cutwidth

variable [Fintype V] [Fintype E]

/-- Equation (L.1), product of edge signs on an alternating closed trail.
Multiplying the signs of edges i + 1 through j gives dᵢdⱼ. -/
theorem alternatingTrailSignProduct (H : SignedGraph V E) (hH : Loopless H)
    (τ : AlternatingClosedTrail H) (i j : Fin τ.n) (hij : i < j) :
    (∏ t ∈ Finset.Ioc i j, H.σ (τ.e t)) = τ.d i * τ.d j := by
  sorry

variable [DecidableEq V]

/-- Lemma L.1 (Balancing the ends). Add at most b vertices and b edges to obtain
loopless H⁺ with zero imbalance at every vertex and packing bounds a⁺ and q⁺.
Restricting any order along the inclusion of the old vertices cannot increase width. -/
theorem balancingTheEnds (H : SignedGraph V E) (a q b : ℕ) (hH : Loopless H)
    (ha : WordPackingAtMost H a) (hq : H.PackingAtMost q)
    (hb : ∑ v, |imbalance H v| ≤ (b : ℤ)) :
    ∃ r s : ℕ, r ≤ b ∧ s ≤ b ∧
      ∃ H' : SignedGraph (V ⊕ Fin r) (E ⊕ Fin s), Extends H H' ∧ BalancedEnds H' a q b ∧
        ∀ π : (V ⊕ Fin r) ↪ ℕ, width H (Function.Embedding.inl.trans π) ≤ width H' π := by
  sorry

variable {H' : SignedGraph V E} {a q b : ℕ}

/-- Lemma L.2 (Alternating Euler tours). Each component of H⁺ with an edge admits
an alternating Euler tour. Each vertex occurs at most 2a⁺ times on the tour and
has degree at most 4a⁺. -/
theorem alternatingEulerTours (hH : BalancedEnds H' a q b)
    (C : (underlying H').ConnectedComponent) (hC : (componentEdges H' C).Nonempty) :
    Nonempty (EulerTour H' C) ∧ ∀ τ : EulerTour H' C, ∀ v ∈ C.supp,
      (Finset.univ.filter fun i ↦ τ.v i = v).card ≤ 2 * aPlus a b ∧
      degree H' v ≤ 4 * aPlus a b := by
  sorry

variable {C : (underlying H').ConnectedComponent}

/-- Lemma L.3 (Disjoint witnesses). Fix an alternating Euler tour of a component
of H⁺. Fewer than c_wit pairwise disjoint witnesses can occur on it. -/
theorem disjointWitnesses (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓕 : Finset (Set (Fin τ.n))) (h𝓕 : ∀ X ∈ 𝓕, Witness τ X)
    (hd : (𝓕 : Set (Set (Fin τ.n))).Pairwise Disjoint) :
    𝓕.card < cWit a q b := by
  sorry

/-- Lemma L.4 (Orderly contacts). On the initial tracks of the Euler tour, each
offending pair gives a witness. Cutting further into at most k₁ vertex-simple tracks
eliminates offending pairs and allows compatible orientations. Both properties
persist under every further cut into consecutive pieces. -/
theorem orderlyContacts (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓣 : Finset (Set (Fin τ.n))) (h𝓣 : InitialTracks τ 𝓣) :
    (∀ S ∈ 𝓣, ∀ T ∈ 𝓣, S ≠ T → ∀ s₁ t₁ s₂ t₂, OffendingPair τ S T s₁ t₁ s₂ t₂ →
      Witness τ (Set.Icc s₁ s₂ ∪ Set.uIcc t₁ t₂)) ∧
    ∃ 𝓣', Refines τ 𝓣' 𝓣 ∧ 𝓣'.card ≤ k₁ a q b ∧ Orderly τ 𝓣' ∧
      ∀ 𝓣'', Refines τ 𝓣'' 𝓣' → Orderly τ 𝓣'' := by
  sorry

/-- Lemma L.5 (Parallel chains). On tracks satisfying Lemma L.4(ii), no list of
c_list distinct tracks carries c_ch parallel chains, even after further cutting. -/
theorem parallelChains (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓣 : Finset (Set (Fin τ.n))) (h𝓣 : Tracks τ 𝓣) (ho : Orderly τ 𝓣)
    {j : ℕ} (hj : j + 1 = cList a b) (T : Fin (j + 1) → Set (Fin τ.n))
    (hT : ∀ i, T i ∈ 𝓣) (hd : Function.Injective T) :
    ¬ ∃ ζ : Fin (cCh a b) → Chain τ T, Parallel ζ := by
  sorry

/-- Lemma L.6 (Parallel returns). Starting with the at most k₁ orderly tracks
of Lemma L.4(ii), cut further into at most c_tr tracks so that each family of
parallel returns has fewer than c_ret members. -/
theorem parallelReturns (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓣 : Finset (Set (Fin τ.n))) (h𝓣 : Tracks τ 𝓣) (ho : Orderly τ 𝓣)
    (hk : 𝓣.card ≤ k₁ a q b) :
    ∃ 𝓣', Refines τ 𝓣' 𝓣 ∧ 𝓣'.card ≤ cTr a q b ∧ FewParallelReturns τ 𝓣' a b := by
  sorry

/-- Lemma L.7 (Disjoint paths across a cut). Among the tracks of Lemma L.6,
choose any k tracks 𝓣 and cut one of them into a prefix L and a suffix R. At most
hₖ vertex-disjoint paths of Ĥ[𝓣] join L to R, counting endpoints in disjointness. -/
theorem disjointPathsAcrossCut (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓢 : Finset (Set (Fin τ.n))) (h𝓢 : Tracks τ 𝓢) (ho : Orderly τ 𝓢)
    (hs : 𝓢.card ≤ cTr a q b) (hr : FewParallelReturns τ 𝓢 a b)
    (𝓣 : Finset (Set (Fin τ.n))) (h𝓣 : 𝓣 ⊆ 𝓢) (T : Set (Fin τ.n)) (hT : T ∈ 𝓣)
    (L R : Set (Fin τ.n)) (hc : Cut T L R) {r : ℕ} (P : Fin r → PathAcross τ 𝓣 L R)
    (hd : Pairwise fun i j ↦ List.Disjoint (P i).path.val.support (P j).path.val.support) :
    r ≤ h a b 𝓣.card := by
  sorry

end GroupOptimization.DeltaModularIP
