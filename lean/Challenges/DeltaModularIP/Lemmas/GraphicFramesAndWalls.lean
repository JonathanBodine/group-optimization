module

public import Challenges.DeltaModularIP.Shared.GraphicFrames

/-!
# Appendix C. Graphic frames and walls

The two numbered displays concern comparison profiles and the quotient onto 𝓠.
The lemmas concern binary spaces, clique models and modular lists.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function
open scoped Classical
local notation "𝔽₂" => ZMod 2

open Cliques (pair Modular SpanningSide CliqueModel)
open GraphicFrames

/-- Equation (C.1), comparison profiles in the proof of Proposition 7.2.
On S, Ψ and Ξ denote the paper's checked Ψ and Ξ for V = bin L and a regular comparison V',
respectively. On the complementary shore R, Φ and Χ denote the unchecked Ψ and Ξ.
For every such V' in block form, the symmetric distance is the sum of the two private costs
(distances between private row spaces) plus q + t minus twice the dimension of the space of
coefficient pairs common to both shores. We move this term left to avoid truncated subtraction. -/
theorem comparisonProfiles {S R : Type} [Fintype S] [Fintype R]
    {D b q t : ℕ} (_hD : 1 ≤ D) (L : RationalSpace (S ⊕ R)) (_hμ : μ L ≤ D)
    (Ψ : ShoreBlock S q) (Φ : ShoreBlock R q) (Ξ : ShoreBlock S t) (Χ : ShoreBlock R t)
    (hV : bin L = blocks Ψ Φ) (_hcut : conn L (Set.range Sum.inl) = q) (_hb : q ≤ b)
    (_hsect : Regular Ψ.privateRows) (_hproj : Regular Ψ.projection)
    (_hreg : Regular (blocks Ξ Χ)) :
    dsym (bin L) (blocks Ξ Χ) +
        2 * finrank 𝔽₂ ↥(commonCoefficients Ψ Ξ ⊓ commonCoefficients Φ Χ) =
      dsym Ψ.privateRows Ξ.privateRows + dsym Φ.privateRows Χ.privateRows + q + t := by
  sorry

/-- Lemma C.1 (Elementary vectors). The rows are elementary and elementary vectors
span. The overlap components give disjoint supports and a direct sum, with an
intrinsic partition including unused coordinates. There is one part exactly when
C is nonempty and T has no nontrivial splitting. The sum along an induced path is the unique
nonzero vector supported on its support. In a connected space an elementary
vector can meet two nonzero forms simultaneously. Every elementary vector
occurs as a row of some coordinate basis. -/
theorem elementaryVectors {C : Type} [Fintype C] (T : BinarySpace C) (B : CoordinateBasis T) :
    (∀ i, Elementary T (B.row i)) ∧ Submodule.span 𝔽₂ {w | Elementary T w} = T ∧
    (Pairwise fun K L ↦ Disjoint (B.componentSupport K) (B.componentSupport L)) ∧
    iSupIndep B.componentSpan ∧ (⨆ K, B.componentSpan K) = T ∧
    (∀ w, Elementary T w → ∃ K, w ∈ B.componentSpan K) ∧
    Setoid.IsPartition B.parts ∧ B.parts = {S | Component T S} ∧
    (∀ B' : CoordinateBasis T, B.parts = B'.parts) ∧
    (B.parts.ncard = 1 ↔ Nonempty C ∧ NoSplitting T) ∧
    (∀ (l : ℕ), 0 < l → ∀ P : SimpleGraph.pathGraph l ↪g B.overlapGraph,
      let s := ∑ i, B.row (P i)
      (∀ w ∈ T, w ≠ 0 → support w ⊆ support s → w = s) ∧ Elementary T s) ∧
    (B.parts.ncard = 1 → ∀ α α' : T →ₗ[𝔽₂] 𝔽₂, α ≠ 0 → α' ≠ 0 →
      ∃ w : T, Elementary T w.val ∧ α w = 1 ∧ α' w = 1) ∧
    (∀ w, Elementary T w → ∃ (B' : CoordinateBasis T) (i : B'.J), B'.row i = w) := by
  sorry

/-- Lemma C.2 (Exact traces). For a component F modulo 𝓗 and two nonzero forms on
B_F, a sublist of F traces exactly a line on which both read one. The forms are
extended to W and required to be nonzero on B_F itself. -/
theorem exactTraces {X W : Type} [Fintype X] [AddCommGroup W] [Module 𝔽₂ W]
    (x : X → W) (𝓗 : Submodule 𝔽₂ W) (F : Set X) (hF : Component (relations x 𝓗) F)
    (α α' : W →ₗ[𝔽₂] 𝔽₂) (hα : ∃ v ∈ traceSpace x 𝓗 F, α v ≠ 0)
    (hα' : ∃ v ∈ traceSpace x 𝓗 F, α' v ≠ 0) :
    ∃ S ⊆ F, ∃ v : W, traceSpace x 𝓗 S = Submodule.span 𝔽₂ {v} ∧
      α v = 1 ∧ α' v = 1 := by
  sorry

/-- Lemma C.3 (Star planes). In a connected cell reading the plane of a triple,
every elementary private dependency reading a pair belongs to a plane with just
three nonzero dependencies on its support, all elementary and reading the three
pairs. All nonzero types occur. Keeping any one position of each type gives
independent private parts on the contracted set and the three star identities. -/
theorem starPlanes {E Θ D G : Type} [Fintype E] [Fintype Θ] [Fintype D]
    [AddCommGroup G] [Module 𝔽₂ G] [Fintype G]
    (Y : GraphicFrame E Θ D) (hY : Y.SmallCells) (η : E → G) (c : D) (T : Set Θ)
    (hT : T.ncard = 3) (hconn : NoSplitting (privateDependencies Y c))
    (hread : (privateDependencies Y c).map (reading Y c) = evenOn T)
    (x : Cell Y c → 𝔽₂) (hx : Elementary (privateDependencies Y c) x)
    (hpair : (support (reading Y c x)).ncard = 2) :
    ∃ y ∈ privateDependencies Y c,
      finrank 𝔽₂ (Submodule.span 𝔽₂ {x, y}) = 2 ∧
      {w | w ∈ privateDependencies Y c ∧ w ≠ 0 ∧ support w ⊆ support x ∪ support y} =
        {x, y, x + y} ∧
      (∀ w ∈ ({x, y, x + y} : Set (Cell Y c → 𝔽₂)), Elementary (privateDependencies Y c) w) ∧
      reading Y c '' {x, y, x + y} = {z : Θ → 𝔽₂ | support z ⊆ T ∧ (support z).ncard = 2} ∧
      (∃ a b d, ThreeTypes x y a b d) ∧
      ∀ a b d, ThreeTypes x y a b d → StarContraction Y c η x y a b d := by
  sorry

/-- Lemma C.4 (Enclosures). The order bounds the number of branches met by the first side.
If the sum of the two orders is below p, the join and meet are enclosures with the same
total order, giving subadditivity of ρ. When 2ρ(S) < p there is a greatest minimum enclosure.
A free set S with |S| + 1 < p extends freely by any vertex outside that enclosure's first side.
Taking the least bounds j in `RhoLe` recovers the inequalities for ρ itself. -/
theorem enclosures {V : Type} [Fintype V] {p : ℕ} (H : SimpleGraph V) (K : CliqueModel H p) :
    (∀ I B, Encloses K ∅ I B →
      {i | ¬ Disjoint (K.branch i) I}.ncard ≤ (I ∩ B).ncard) ∧
    (∀ I₁ B₁ I₂ B₂, Encloses K ∅ I₁ B₁ → Encloses K ∅ I₂ B₂ →
      (I₁ ∩ B₁).ncard + (I₂ ∩ B₂).ncard < p →
      Encloses K ∅ (I₁ ∪ I₂) (B₁ ∩ B₂) ∧ Encloses K ∅ (I₁ ∩ I₂) (B₁ ∪ B₂) ∧
        ((I₁ ∪ I₂) ∩ (B₁ ∩ B₂)).ncard + ((I₁ ∩ I₂) ∩ (B₁ ∪ B₂)).ncard =
          (I₁ ∩ B₁).ncard + (I₂ ∩ B₂).ncard) ∧
    (∀ S₁ S₂ j₁ j₂, RhoLe K S₁ j₁ → RhoLe K S₂ j₂ → j₁ + j₂ < p →
      RhoLe K (S₁ ∪ S₂) (j₁ + j₂)) ∧
    (∀ S j, RhoLe K S j → 2 * j < p → ∃ I B, GreatestMinimum K S I B) ∧
    (∀ S I B v, Free K S → S.ncard + 1 < p → GreatestMinimum K S I B →
      v ∉ I → Free K (insert v S)) := by
  sorry

/-- Lemma C.5 (Parity cells). A connected graph with the four-neighbor bound
admits a connected partition with one terminal per cell and at least four cells
odd on the prescribed even set of size at least four. Consequently an even set
occurring alongside the graph edges in a list modular at ev(T) has size at most two.
For this consequence we use vertex coordinates. One may restrict the list to the
edges and the extra column, since modularity tests every sublist. -/
theorem parityCells {V : Type} [Fintype V] (H : SimpleGraph V) (hH : H.Connected)
    (T : Set V) (hT : 4 ≤ T.ncard) (hneighbors : FourNeighbors H T)
    (Y : Set V) (heven : Even Y.ncard) :
    (4 ≤ Y.ncard → ParityCells H T Y) ∧
    (∀ {I : Type} [Fintype I] (x : I → V → 𝔽₂),
      (∀ u v, H.Adj u v → pair u v ∈ Set.range x) →
      Y.indicator (fun _ ↦ (1 : 𝔽₂)) ∈ Set.range x →
      Modular x (evenOn T) LinearMap.id → Y.ncard ≤ 2) := by
  sorry

/-- Lemma C.6 (Triple reduction). Assume Lemma 7.5 in ranks below r. A rank-r
modular list violating (V) still has a graphic representation extending 𝓠 if
each violation with the clique on the second side has order two, first side
of rank three and exactly three distinct columns outside the second span. -/
theorem tripleReduction {I W T : Type} [Fintype I] [AddCommGroup W] [Module 𝔽₂ W]
    [Fintype W] [Fintype T] (r : ℕ) (_ih : GraphicBelow r) (L : ModularList I W T)
    (hr : finrank 𝔽₂ W = r) (_hV : ¬ SpanningSide L.x L.𝓠 L.t)
    (hcuts : L.TripleViolations) : L.Graphic := by
  sorry

/-- Equation (C.2), quotient onto 𝓠 in the proof of Lemma 7.5. Take a simple modular list of
rank at least five satisfying (V), a nonspanning cut (X, Y) of order three with clique side Y,
and a maximum common independent set I₀ in Y. Matroid intersection gives ⟨Y⟩ = 𝓠 + ⟨I₀⟩.
Let π be the quotient by ⟨I₀⟩. For every sublist S ⊆ X, π maps both ⟨S⟩ ∩ ⟨Y⟩ and the
terminal trace ⟨S ∪ I₀⟩ ∩ 𝓠 onto π(⟨S⟩) ∩ π(𝓠). Under the identification of 𝓠 with π(𝓠),
this common space is spanned by pairs in the original terminal coordinates. -/
theorem quotientOntoClique {I W T : Type} [Fintype I] [AddCommGroup W] [Module 𝔽₂ W]
    [Fintype W] [Fintype T] (L : ModularList I W T) (_hr : 5 ≤ finrank 𝔽₂ W)
    (_hV : SpanningSide L.x L.𝓠 L.t) (X Y : Set I) (_hcut : L.ThreeCut X Y)
    (I₀ : Set I) (_hI : I₀ ⊆ Y)
    (_hind : CommonIndependent L.x (columnSpan L.x X ⊓ columnSpan L.x Y) L.𝓠 I₀)
    (_hmax : ∀ J ⊆ Y, CommonIndependent L.x (columnSpan L.x X ⊓ columnSpan L.x Y) L.𝓠 J →
      J.ncard ≤ I₀.ncard) :
    ∀ S ⊆ X,
      let π := (columnSpan L.x I₀).mkQ
      let U := columnSpan L.x (S ∪ I₀) ⊓ L.𝓠
      let P := U.map L.t
      (columnSpan L.x S ⊓ columnSpan L.x Y).map π = (columnSpan L.x S).map π ⊓ L.𝓠.map π ∧
      (columnSpan L.x S).map π ⊓ L.𝓠.map π = U.map π ∧
      P ≤ Submodule.span 𝔽₂ {z | z ∈ P ∧ (support z).ncard ≤ 2} := by
  sorry

end GroupOptimization.DeltaModularIP
