module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Shared.CliqueBounds

/-!
# Section 7. Large cliques, grids and walls

Coordinates of minors retain their element labels. A sequence has ground sets E i
which may vary with i. We number its terms from zero, so the minimality threshold
for term i in Proposition 7.3 is i + 1.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2

namespace Cliques

variable {E Θ I W K : Type} [Field K] [AddCommGroup W] [Module 𝔽₂ W]

/-- Section 7, conventions. A family of binary columns represents the evaluations
of all linear forms on those columns. -/
def Represents (x : E → W) (V : BinarySpace E) : Prop :=
  ∀ y, y ∈ V ↔ ∃ α : W →ₗ[𝔽₂] 𝔽₂, ∀ e, y e = α (x e)

/-- Proposition 7.2. On the unchanged shore, compare the projection and section
in the original labels. The section sets every coordinate of S' to zero. -/
def Unchanged {S' : Type} (S : Set E) (L : Submodule K (E → K))
    (L' : Submodule K (S' ⊕ ↥(Sᶜ) → K)) : Prop :=
  L'.map (read K Sum.inr) = proj L Sᶜ ∧
    (L' ⊓ LinearMap.ker (read K Sum.inl)).map (read K Sum.inr) = sect L Sᶜ

/-- Proposition 7.3. Unbounded distance (ordinary or symmetric) among
binary reductions with maximal-minor ratio at most D. -/
def Unbounded (δ : ∀ {X : Type}, BinarySpace X → ℕ) (D : ℕ) : Prop :=
  ∀ n : ℕ, ∃ (X : Type) (_ : Fintype X) (L : RationalSpace X), μ L ≤ D ∧ n ≤ δ (bin L)

/-- Proposition 7.3. Minimize the number of elements at the given threshold. -/
def Minimal [Fintype E] (D n : ℕ) (L : RationalSpace E) : Prop :=
  μ L ≤ D ∧ n ≤ sdreg (bin L) ∧ ∀ (X : Type) [Fintype X] (M : RationalSpace X),
    μ M ≤ D → n ≤ sdreg (bin M) → Nat.card E ≤ Nat.card X

/-- Proposition 7.3(i)–(iii). The two layer bounds, divergence of distance
and size, and the same small-shore bound throughout the sequence. -/
def SequenceBounds {E : ℕ → Type} [∀ i, Fintype (E i)]
    (V : ∀ i, BinarySpace (E i)) (k : ℕ) (s : ℕ → ℕ) : Prop :=
  (∀ i, layers (V i) ≤ k ∧ layers (dual (V i)) ≤ k) ∧
    Tendsto (fun i ↦ dreg (V i)) atTop atTop ∧
    Tendsto (fun i ↦ Nat.card (E i)) atTop atTop ∧
    Monotone s ∧ (∀ q, 0 < s q) ∧ ∀ i, SmallSides (V i) s

/-- Theorem 7.4. The columns indexed by Q are precisely the distinct pairs
on Θ. All other columns S e are even and the clique spans V. -/
def SpanningClique [Fintype Θ] (V : BinarySpace E) (Q : Set E) (S : E → Θ → 𝔽₂) : Prop :=
  Represents S V ∧ finrank 𝔽₂ V + 1 = Nat.card Θ ∧ (∀ e, S e ∈ ev Θ) ∧
    Set.BijOn S Q {x | (support x).ncard = 2}

/-- Proposition 7.9. Ordinary vertices embed in Θ i. One d bounds the hub and hidden dimensions and
the separation order in (d). For each fixed ω, uniformly over enclosures I of order ≤ ω, the number
of distinct links and stars meeting Q with at least two contacts outside I tends to infinity. -/
def Localized {E : ℕ → Type} (V : ∀ i, BinarySpace (E i)) (Q : ∀ i, Set (E i))
    (Θ : ℕ → Type) (a : ℕ) : Prop :=
  ∃ (V' : ∀ i, BinarySpace (E i)) (H : ∀ i, Hub (E i)) (d : ℕ) (m : ℕ → ℕ)
    (M : ∀ i, CliqueModel (H i).adjacency (m i)),
    (∀ i, dist (V i) (V' i) ≤ a ∧ Nonempty ((H i).O ↪ Θ i) ∧
      (H i).Presentation (V' i) d ∧ (H i).Groups) ∧
    Tendsto m atTop atTop ∧
    (∀ ω N : ℕ, ∀ᶠ i in atTop, ∀ I, (H i).Enclosure (M i) ω I →
      N ≤ (H i).survivors (Q i) I) ∧
    ∀ i, (H i).Local (M i) d

end Cliques

open Cliques

/-! ### Statements in paper order -/

/-- Equation (7.1), Lipschitz bound for the layer number. Its change is at
most the symmetric distance, which is at most twice the distance. -/
theorem layerNumberLipschitz {E : Type} [Fintype E] (V V' : BinarySpace E) :
    ((layers V : ℤ) - layers V').natAbs ≤ dsym V V' ∧ dsym V V' ≤ 2 * dist V V' := by
  sorry

/-- Lemma 7.1 (The cost of a cut with regular sides). Every optimal regular
comparison costs at most 2q on the section and projection at S and has cut
order at most 5q there. -/
theorem costOfCutWithRegularSides {E : Type} [Fintype E] (V : BinarySpace E) (S : Set E)
    (_hsect : Regular (sect V S)) (hproj : Regular (proj V S))
    (V' : BinarySpace E) (hreg : Regular V') (hmin : dsym V V' = sdreg V) :
    let q := conn V S
    dsym (sect V S) (sect V' S) ≤ 2 * q ∧ dsym (proj V S) (proj V' S) ≤ 2 * q ∧
      conn V' S ≤ 5 * q := by
  sorry

/-- Proposition 7.2 (Bounded replacement of a shore). Replace S by a bounded
shore preserving μ, symmetric distance to regularity, both cut orders, both
spaces on the opposite shore and regularity on the new shore. -/
theorem boundedReplacementOfShore (D b : ℕ) (hD : 1 ≤ D) :
    ∃ M : ℕ, ∀ (E : Type) [Fintype E] (L : RationalSpace E) (S : Set E),
      μ L ≤ D → conn L S = conn (bin L) S → conn (bin L) S ≤ b →
      Regular (sect (bin L) S) → Regular (proj (bin L) S) →
      ∃ (S' : Type) (_ : Fintype S') (L' : RationalSpace (S' ⊕ ↥(Sᶜ))),
        let A := Set.range (Sum.inl : S' → S' ⊕ ↥(Sᶜ))
        Nat.card S' ≤ M ∧ μ L' = μ L ∧ sdreg (bin L') = sdreg (bin L) ∧
          conn L' A = conn (bin L') A ∧ conn (bin L') A = conn L S ∧
          Unchanged S L L' ∧ Unchanged S (bin L) (bin L') ∧
          Regular (sect (bin L') A) ∧ Regular (proj (bin L') A) := by
  sorry

/-- Proposition 7.3 (Minimal counterexamples). Unbounded ordinary distance gives a least D
for unbounded symmetric distance and a sequence minimizing ground-set size at each threshold
i + 1. For every such choice, D ≥ 2 and (i)–(iv) hold, with the same layer and small-shore
bounds in both polarities, diverging distance and size, and the stated dual reductions and μ bound. -/
theorem minimalCounterexamples (D₀ : ℕ) (h₀ : Unbounded (@dreg) D₀) :
    (∃ D : ℕ, IsLeast {a | Unbounded (@sdreg) a} D ∧
      ∃ (E : ℕ → Type) (_ : ∀ i, Fintype (E i)) (L : ∀ i, RationalSpace (E i)),
        ∀ i, Minimal D (i + 1) (L i)) ∧
    ∀ D : ℕ, IsLeast {a | Unbounded (@sdreg) a} D →
      ∀ {E : ℕ → Type} [∀ i, Fintype (E i)] (L : ∀ i, RationalSpace (E i)),
        (∀ i, Minimal D (i + 1) (L i)) →
        let V := fun i ↦ bin (L i)
        let k := 2 * Nat.log 2 D
        2 ≤ D ∧ ∃ s : ℕ → ℕ, SequenceBounds V k s ∧
          SequenceBounds (fun i ↦ dual (V i)) k s ∧
          ∀ i, bin (dual (L i)) = dual (V i) ∧ μ (dual (L i)) ≤ D := by
  sorry

/-- Theorem 7.4 (Spanning cliques). A single subspace of bounded dimension
corrects every other column to zero or a pair, and the same bound controls
the distance to regularity. -/
theorem spanningCliques (k : ℕ) :
    let b := f k
    ∀ (E Θ : Type) [Fintype E] [Fintype Θ] (V : BinarySpace E)
      (Q : Set E) (S : E → Θ → 𝔽₂), layers V ≤ k → SpanningClique V Q S →
      (∃ Y : BinarySpace Θ, finrank 𝔽₂ Y ≤ b ∧
        ∀ e ∉ Q, ∃ u ∈ Y, ∃ p, ZeroOrPair p ∧ S e = u + p) ∧ dreg V ≤ b := by
  sorry

/-- Lemma 7.5 (Modular cliques are graphic). Let |T| ≥ 4 and suppose pairs span ⟨S⟩ ∩ Q for every
sublist S. If every cut of order ≤ 2 has a spanning side after adjoining all pairs, then t on Q
extends to a linear embedding of W into ev (T ⊕ U) sending each column to zero or a pair. -/
theorem modularCliquesAreGraphic {I W T : Type} [Fintype I] [Fintype T]
    [AddCommGroup W] [Module 𝔽₂ W] [Fintype W] (x : I → W)
    (hspan : Submodule.span 𝔽₂ (Set.range x) = ⊤) (Q : Submodule 𝔽₂ W)
    (t : W →ₗ[𝔽₂] (T → 𝔽₂)) (hT : 4 ≤ Fintype.card T) (hinj : Set.InjOn t (Q : Set W))
    (hfull : Q.map t = ev T) (hmod : Modular x Q t) (hcut : SpanningSide x Q t) :
    ∃ (U : Type) (_ : Fintype U) (ψ : W →ₗ[𝔽₂] (T ⊕ U → 𝔽₂)), Injective ψ ∧
      (∀ w, ψ w ∈ ev (T ⊕ U)) ∧ (∀ w ∈ Q, ψ w = Sum.elim (t w) 0) ∧
      ∀ e, ZeroOrPair (ψ (x e)) := by
  sorry

/-- Theorem 7.6 (Geelen and Gerards, Theorems 1.3 and 2.8). A large labeled
clique yields a balanced majority block after few deletions or a clique over a
strictly larger subgroup using its edges. A large ordinary clique minor forces
a labeled clique minor with all gains zero. -/
theorem geelenGerards (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ) (hn : 1 ≤ n) :
    (∀ (G' : AddSubgroup G) (U E : Type) [Fintype U] [Fintype E]
      (H : GainGraph G U E) (R : Set E), H.LabeledMinor G' (32 * n * Nat.card G ^ 2) R →
      (∃ X J : Set U, X.ncard < 8 * n * Nat.card G ^ 2 ∧ H.Majority R X J ∧
        (∀ J', H.Majority R X J' → J' = J) ∧ H.BalancedOn G' J) ∨
      ∃ G'' : AddSubgroup G, G' < G'' ∧ ∃ R' ⊆ R, H.LabeledMinor G'' n R') ∧
    ∃ l : ℕ, ∀ (U E : Type) [Fintype U] [Fintype E] (H : GainGraph G U E),
      Nonempty (CliqueModel (H.graph Set.univ) l) → ∃ R, H.LabeledMinor ⊥ n R := by
  sorry

/-- Lemma 7.7 (Rooted sets with adjacent spares). Under the separation
condition, obtain a disjoint connected set for each root and t further
connected sets, each spare adjacent to all the other sets. -/
theorem rootedSetsWithAdjacentSpares {U : Type} [Fintype U] (r t p : ℕ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hp : 3 * r / 2 + t ≤ p) (H : SimpleGraph U)
    (C : CliqueModel H p) (X : Set U) (hX : X.ncard = r)
    (hsep : ∀ A B, Separation H A B → (A ∩ B).ncard < r → X ⊆ A →
      ∀ j, ¬ Disjoint A (C.branch j)) :
    ∃ Y : ↥X ⊕ Fin t → Set U, (Pairwise fun i j ↦ Disjoint (Y i) (Y j)) ∧
      (∀ i, (H.induce (Y i)).Connected) ∧ (∀ x : X, Y (.inl x) ∩ X = {x.val}) ∧
      ∀ j, Disjoint (Y (.inr j)) X ∧ ∀ i, i ≠ .inr j → Adjacent H (Y (.inr j)) (Y i) := by
  sorry

/-- Proposition 7.8 (Gain balancing at a large clique model). Assume layers V ≤ k, dist V Y ≤ t
and growing clique minors on Q with ≤ c elements per cell. On a subsequence, refine to connected
cells and move three elements from Q to P. Gain and hidden dimensions are ≤ t. Deleting ≤ d ordinary
vertices leaves a block with a growing pinned model and shifted traversal gains of rank ≤ f(k). -/
theorem gainBalancingAtLargeCliqueModel (k t c : ℕ) {E Θ : ℕ → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (Θ i)] (V Y : ∀ i, BinarySpace (E i))
    (F : ∀ i, Frame (E i) (Θ i)) (P Q : ∀ i, Set (E i)) (n : ℕ → ℕ)
    (hl : ∀ i, layers (V i) ≤ k) (hY : ∀ i, (F i).F.Represents (Y i))
    (hd : ∀ i, dist (V i) (Y i) ≤ t) (hQ : ∀ i, CliqueAfter (V i) (P i) (Q i) (n i))
    (hn : Tendsto n atTop atTop) (hc : ∀ i, (F i).FewPerCell (Q i) c) :
    ∃ (σ : ℕ → ℕ) (d : ℕ) (m : ℕ → ℕ), StrictMono σ ∧ Tendsto m atTop atTop ∧
      ∀ i, (F (σ i)).GainBalancing (V (σ i)) (P (σ i)) (Q (σ i)) k t d (m i) := by
  sorry

/-- Proposition 7.9 (Hub localization). Assume layers V ≤ K, connected cells and bounded gain and
hidden dimensions. Suppose bounded deletions leave growing pinned models in blocks with zero
traversal gains. For b = f(K), a subsequence has presentations within b + f(K + 2b) with bounded
hub and hidden dimensions, local hidden space and the survival property of `Localized`. -/
theorem hubLocalization (K : ℕ) {E Θ : ℕ → Type} [∀ i, Fintype (E i)]
    [∀ i, Fintype (Θ i)] (V : ∀ i, BinarySpace (E i)) (F : ∀ i, Frame (E i) (Θ i))
    (P Q : ∀ i, Set (E i)) (hl : ∀ i, layers (V i) ≤ K) (d : ℕ) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hG : ∀ i, (F i).ZeroGains (V i) (P i) (Q i) d (m i)) :
    let b := f K
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Localized (fun i ↦ V (σ i)) (fun i ↦ Q (σ i)) (Θ ∘ σ) (b + f (K + 2 * b)) := by
  sorry

/-- Theorem 7.10 (Large cliques force a graphic frame). At bounded layer
number, a sufficiently large clique minor gives a nearby frame with boundedly
many of the specified clique elements per cell. -/
theorem largeCliquesForceGraphicFrame (k : ℕ) :
    let b := frameDistanceBound k
    let c := Nat.choose (2 * b + 3) 2
    ∃ n₀ : ℕ, ∀ (E : Type) [Fintype E] (V : BinarySpace E) (Q : Set E) (n : ℕ),
      layers V ≤ k → CliqueOn V Q n → n₀ ≤ n →
      ∃ (Y : BinarySpace E) (Θ : Type) (_ : Fintype Θ) (F : Frame E Θ),
        F.F.Represents Y ∧ dist V Y ≤ b ∧ F.FewPerCell Q c := by
  sorry

/-- Theorem 7.11 (No large cliques in a counterexample sequence). Bounded
layers and small shores with diverging distance to regularity give a uniform
upper bound on clique minor orders in both polarities. -/
theorem noLargeCliquesInCounterexampleSequence (k : ℕ) (s : ℕ → ℕ)
    (hs : Monotone s) (hpos : ∀ q, 0 < s q) {E : ℕ → Type} [∀ i, Fintype (E i)]
    (V : ∀ i, BinarySpace (E i)) (hl : ∀ i, layers (V i) ≤ k)
    (hd : Tendsto (fun i ↦ dreg (V i)) atTop atTop) (hS : ∀ i, SmallSides (V i) s) :
    ∃ b : ℕ, ∀ i n Q, CliqueOn (V i) Q n ∨ CliqueOn (dual (V i)) Q n → n ≤ b := by
  sorry

/-- Theorem 7.12 (Geelen, Gerards and Whittle, Theorem 1.1). Over each
finite field, sufficiently large branch-width forces a minor isomorphic to
the cycle matroid of the grid on (m + 1)² vertices. U is the row space of
any representation of the input matroid. -/
theorem geelenGerardsWhittle (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 1 ≤ m) :
    ∃ ω : ℕ, ∀ (E : Type) [Fintype E] (U : Submodule K (E → K)),
      ω ≤ branchWidth U → GridMatroidMinor U (m + 1) := by
  sorry

/-- Lemma 7.13 (Small sides force large branch-width). If the branch-width
is at most w and the smaller shores are controlled by s, then |E| ≤ 3s(w). -/
theorem smallSidesForceLargeBranchWidth {E : Type} [Fintype E] (V : BinarySpace E)
    (hE : 2 ≤ Nat.card E) (s : ℕ → ℕ) (hs : Monotone s) (hS : SmallSides V s)
    (w : ℕ) (hw : branchWidth V ≤ w) : Nat.card E ≤ 3 * s w := by
  sorry

/-- Corollary 7.14 (Grids in a counterexample sequence). With one small-shore
bound and diverging ground set sizes, all sufficiently late terms have the
cut space of each prescribed grid as a minor, up to relabeling. -/
theorem gridsInCounterexampleSequence {E : ℕ → Type} [∀ i, Fintype (E i)]
    (V : ∀ i, BinarySpace (E i)) (hE : Tendsto (fun i ↦ Nat.card (E i)) atTop atTop)
    (s : ℕ → ℕ) (hs : Monotone s) (hS : ∀ i, SmallSides (V i) s)
    (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ i in atTop, CoordinateMinor (V i) (gridCut m) := by
  sorry

/-- Theorem 7.15 (Walls from grids). A sufficiently large grid minor at
bounded layer number yields a subdivided wall of order r whose cut space
is exactly a projection of the space or its orthogonal complement. -/
theorem wallsFromGrids (k r : ℕ) (hr : 4 ≤ r) :
    let m₀ := gridWallThreshold k r
    ∀ (E : Type) [Fintype E] (V : BinarySpace E) (m : ℕ),
      layers V ≤ k → 1 ≤ m → m₀ ≤ m → CoordinateMinor V (gridCut m) →
      ∃ H : Wall E r, proj V H.edges = H.cut ∨ proj (dual V) H.edges = H.cut := by
  sorry

/-- Theorem 7.16 (Exact rational walls). For bounded μ and binary error b,
a sufficiently large subdivided wall contains a subdivided wall of order t
with an orientation giving the exact rational projection. -/
theorem exactRationalWalls (D b t : ℕ) (hD : 1 ≤ D) (ht : 4 ≤ t) :
    let c := Nat.log 2 D
    let h := max b c
    let r₀ := wallDescentOrder h t c
    ∀ (E : Type) [Fintype E] (L : RationalSpace E) (r : ℕ) (H : Wall E r),
      μ L ≤ D → r₀ ≤ r → dist (proj (bin L) H.edges) H.cut ≤ b →
      ∃ H' : Wall E t, H.Subwall H' ∧ ∃ o, proj L H'.edges = H'.grad o := by
  sorry

/-- Proposition 7.17 (Excluded clique minors and exact walls). Exclude a common
clique minor in both polarities. Pass to a subsequence and choose one polarity
for the entire sequence, obtaining exact oriented walls of diverging orders
with the same bounds as in Proposition 7.3(i)–(iii). -/
theorem wallsInMinimalCounterexample (D k : ℕ) (hD : 1 ≤ D) (s : ℕ → ℕ)
    {E : ℕ → Type} [∀ i, Fintype (E i)] (L : ∀ i, RationalSpace (E i))
    (hL : ∀ i, μ (L i) ≤ D) (hV : SequenceBounds (fun i ↦ bin (L i)) k s) :
    ∃ p : ℕ, 5 ≤ p ∧ (∀ i, BinaryReduction.ExcludesClique (bin (L i)) p) ∧
      ∃ (σ : ℕ → ℕ) (flip : Bool) (t : ℕ → ℕ), StrictMono σ ∧ Tendsto t atTop atTop ∧
        let M := fun i ↦ if flip then dual (L (σ i)) else L (σ i)
        SequenceBounds (fun i ↦ bin (M i)) k s ∧
        ∀ i, μ (M i) ≤ D ∧ BinaryReduction.ExcludesClique (bin (M i)) p ∧
          ∃ (H : Wall (E (σ i)) (t i)) (o : H.edges → Bool), proj (M i) H.edges = H.grad o := by
  sorry

end GroupOptimization.DeltaModularIP
