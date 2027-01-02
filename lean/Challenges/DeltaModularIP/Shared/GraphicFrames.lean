module

public import Challenges.DeltaModularIP.Shared.Frames

/-!
# Comparison profiles, star planes, enclosures and modular lists in Appendix C
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.GraphicFrames

open Module Function
open scoped Classical
local notation "𝔽₂" => ZMod 2

open Cliques (ev Modular SpanningSide CliqueModel)

variable {S R : Type} {q t : ℕ}

/-- Appendix C.1, block form reduced modulo two. On one shore, the shared rows have
q coefficients. Reading these on the projection is onto, with kernel there precisely
the span of the private rows. We extend this linear reading off the projection. -/
structure ShoreBlock (S : Type) (q : ℕ) where
  projection : BinarySpace S
  coeff : (S → 𝔽₂) →ₗ[𝔽₂] (Fin q → 𝔽₂)
  onto : projection.map coeff = ⊤

/-- Equation (C.1). The binary span of the private rows of one block. -/
def ShoreBlock.privateRows (Ψ : ShoreBlock S q) : BinarySpace S :=
  Ψ.projection ⊓ LinearMap.ker Ψ.coeff

/-- Appendix C.1. The two shores use the same coefficients on the shared rows.
The ground set is written as the disjoint sum S ⊕ R, with R the complementary shore. -/
def blocks (Ψ : ShoreBlock S q) (Φ : ShoreBlock R q) : BinarySpace (S ⊕ R) :=
  directSum Ψ.projection Φ.projection ⊓ LinearMap.ker
    (Ψ.coeff.comp (read 𝔽₂ Sum.inl) - Φ.coeff.comp (read 𝔽₂ Sum.inr))

/-- Equation (C.1). The pairs (z,w) in 𝓘_S are the shared coefficients of a common
local word. Equivalently the two shared row combinations sum to a sum of private rows. -/
def commonCoefficients (Ψ : ShoreBlock S q) (Ξ : ShoreBlock S t) :
    Submodule 𝔽₂ ((Fin q → 𝔽₂) × (Fin t → 𝔽₂)) :=
  (Ψ.projection ⊓ Ξ.projection).map (Ψ.coeff.prod Ξ.coeff)

variable {C Θ E D G : Type} [Fintype Θ]

/-- Lemma C.3. The three retained positions have types 10, 01 and 11, respectively. -/
def ThreeTypes (x y : C → 𝔽₂) (a b d : C) : Prop :=
  (x a, y a) = (1, 0) ∧ (x b, y b) = (0, 1) ∧ (x d, y d) = (1, 1)

/-- Lemma C.3. The contracted columns have linearly independent private parts. Modulo the span
of their lifts, pairs of retained columns sum to `hat x`, `hat y` and `hat (x + y)`. For a private
dependency `w`, the private sum in `hat w` vanishes, leaving the reading and total gain. -/
def StarContraction [Fintype E] [AddCommGroup G] [Module 𝔽₂ G]
    (Y : GraphicFrame E Θ D) (c : D) (η : E → G) (x y : Cell Y c → 𝔽₂)
    (a b d : Cell Y c) : Prop :=
  let P := (support x ∪ support y) \ {a, b, d}
  let lifted := fun e : Cell Y c ↦ (Y.column e, η e) -- Append the gain, zero in the ungained case.
  let π := (columnSpan lifted P).mkQ -- The hidden space plays no role in this contraction.
  let hat := columnSum lifted
  LinearIndependent 𝔽₂ (fun e : P ↦ (Y.column e.val).2 c) ∧ -- `.2 c` selects cell c's private part.
    π (lifted a) + π (lifted d) = π (hat x) ∧
    π (lifted b) + π (lifted d) = π (hat y) ∧
    π (lifted a) + π (lifted b) = π (hat x) + π (hat y)

variable {V : Type} {p : ℕ} {H : SimpleGraph V}

/-- Lemma C.4. Some enclosure of S has order ≤ j. With no enclosure, ρ(S) has no finite bound. -/
def RhoLe (K : CliqueModel H p) (S : Set V) (j : ℕ) : Prop :=
  ∃ I B, Encloses K S I B ∧ (I ∩ B).ncard ≤ j

/-- Lemma C.4. A free set has ρ(S) = |S|, including attainment. -/
def Free (K : CliqueModel H p) (S : Set V) : Prop :=
  RhoLe K S S.ncard ∧ ∀ I B, Encloses K S I B → S.ncard ≤ (I ∩ B).ncard

/-- Lemma C.4(iii). An enclosure attaining ρ(S). -/
def MinimumEnclosure (K : CliqueModel H p) (S I B : Set V) : Prop :=
  Encloses K S I B ∧ ∀ X Y, Encloses K S X Y → (I ∩ B).ncard ≤ (X ∩ Y).ncard

/-- Lemma C.4(iii). Greatest refers to inclusion of first sides among the minima. -/
def GreatestMinimum (K : CliqueModel H p) (S I B : Set V) : Prop :=
  MinimumEnclosure K S I B ∧ ∀ X Y, MinimumEnclosure K S X Y → X ⊆ I

/-- Appendix C.4. Every nonempty set of nonterminals has at least four outside neighbors. -/
def FourNeighbors (H : SimpleGraph V) (T : Set V) : Prop :=
  ∀ S : Set V, S ⊆ Tᶜ → S.Nonempty → 4 ≤ {v | v ∉ S ∧ ∃ u ∈ S, H.Adj u v}.ncard

/-- Lemma C.5. Pairwise disjoint connected cells cover all vertices of H.
Each cell contains exactly one terminal, which indexes it. At least four cells
meet Y in an odd number of vertices. -/
def ParityCells (H : SimpleGraph V) (T Y : Set V) : Prop :=
  ∃ cell : T → Set V, (⋃ t, cell t) = Set.univ ∧
    Pairwise (fun s t ↦ Disjoint (cell s) (cell t)) ∧
    (∀ t, (H.induce (cell t)).Connected ∧ cell t ∩ T = {t.val}) ∧
    4 ≤ {t | Odd ((cell t ∩ Y).ncard)}.ncard

/-- Appendix C.4. A modular list as in Lemma 7.5, before imposing (V). The
identification t of 𝓠 with the even subsets of T is extended linearly to W. -/
structure ModularList (I W T : Type) [AddCommGroup W] [Module 𝔽₂ W] [Fintype T] where
  x : I → W
  spans : Submodule.span 𝔽₂ (Set.range x) = ⊤
  𝓠 : Submodule 𝔽₂ W
  t : W →ₗ[𝔽₂] (T → 𝔽₂)
  large : 4 ≤ Fintype.card T
  identifies : Set.InjOn t (𝓠 : Set W)
  onto : 𝓠.map t = ev T
  modular : Modular x 𝓠 t

variable {W : Type} [AddCommGroup W] [Module 𝔽₂ W]
variable {T : Type} [Fintype T]
variable {I : Type}

/-- Lemma C.6. The conclusion of Lemma 7.5, with Θ written as the terminals T
and the additional vertices U. The image is even because the columns span and
each is sent to zero or a pair. -/
def ModularList.Graphic (L : ModularList I W T) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (ψ : W →ₗ[𝔽₂] (T ⊕ U → 𝔽₂)), Injective ψ ∧
    (∀ q ∈ L.𝓠, ψ q = Sum.elim (L.t q) 0) ∧
    ∀ i, Cliques.ZeroOrPair (ψ (L.x i))

/-- Lemma C.6. Lemma 7.5 for all spanning lists of rank less than r. -/
def GraphicBelow (r : ℕ) : Prop :=
  ∀ {I W T : Type} [Fintype I] [AddCommGroup W] [Module 𝔽₂ W] [Fintype W] [Fintype T]
    (L : ModularList I W T), finrank 𝔽₂ W < r → SpanningSide L.x L.𝓠 L.t → L.Graphic

/-- Lemma C.6. In a cut with clique side A', the adjoined pairs all lie on
that side, so its span is 𝓠 + ⟨Aᶜ⟩. The count concerns distinct column values. -/
def ModularList.TripleViolations (L : ModularList I W T) : Prop :=
  ∀ A : Set I,
    let U := columnSpan L.x A
    let U' := L.𝓠 ⊔ columnSpan L.x Aᶜ
    U ≠ ⊤ → U' ≠ ⊤ → finrank 𝔽₂ ↥(U ⊓ U') ≤ 2 →
      finrank 𝔽₂ ↥(U ⊓ U') = 2 ∧ finrank 𝔽₂ U = 3 ∧ (Set.range L.x \ (U' : Set W)).ncard = 3

/-- Equation (C.2). In the simplified list the clique is already present on Y,
and no column is zero or repeated. Both sides are nonspanning and the order is three. -/
def ModularList.ThreeCut (L : ModularList I W T) (X Y : Set I) : Prop :=
  Injective L.x ∧ (∀ e, L.x e ≠ 0) ∧ Y = Xᶜ ∧
    (∀ q ∈ L.𝓠, (support (L.t q)).ncard = 2 → q ∈ L.x '' Y) ∧
    columnSpan L.x X ≠ ⊤ ∧ columnSpan L.x Y ≠ ⊤ ∧
    finrank 𝔽₂ ↥(columnSpan L.x X ⊓ columnSpan L.x Y) = 3

/-- Equation (C.2). The columns indexed by J are independent modulo each
of the boundary B and the terminal space 𝓠. -/
def CommonIndependent (x : I → W) (B 𝓠 : Submodule 𝔽₂ W) (J : Set I) : Prop :=
  LinearIndependent 𝔽₂ (fun i : J ↦ B.mkQ (x i)) ∧
    LinearIndependent 𝔽₂ (fun i : J ↦ 𝓠.mkQ (x i))

end GroupOptimization.DeltaModularIP.GraphicFrames
