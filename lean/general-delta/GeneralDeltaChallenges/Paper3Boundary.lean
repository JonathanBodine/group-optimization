import GeneralDeltaChallenges.AngularTube
import GeneralDeltaChallenges.LaminarCollapse
import GeneralDeltaChallenges.GridBoundary

/-!
# Lemma 3.24 — interpolation and the rooted grid tests
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Boundary

open PairRepair Interpolation Matrix SquareTest CyclicTest WallGraph


/-- Part (1), including zero-column matrices. -/
def TripleExclusion : Prop :=
  ∀ H : ℕ → ℕ, (∀ r, 2 ≤ H r) → ∃ C : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J]
    (P : Matrix J I (ZMod 2)),
    (∀ r ≤ C, ∀ Q : Matrix J I (ZMod 2), (P-Q).rank ≤ r → ¬Laminar.forbidden Q (H r)) →
    ∃ Q : Matrix J I (ZMod 2), laminar Q Set.univ ∧ (P-Q).rank ≤ C

/-- The row-space formulation of part (2). A column basis of R is a chart
of W = row(R). A coordinate row vᵢ is the unique row of W with restriction
to that basis equal to the corresponding unit vector. The rows Y vᵢ
are exactly those of R_B⁻¹ H when Y(x R) = x H. -/
def BasisInterpolation : Prop :=
  ∀ c : ℕ, ∃ f₀ : ℕ, ∀ {E : Type} [Fintype E] {d : ℕ} (W : Space E)
    (Y : Bits E →ₗ[ZMod 2] Bits (Fin (d+1))),
    (∀ B, chart W B → low W ((derivative d).comp Y) B c ∨ forest W Y B c) →
    (∀ B, chart W B → low W ((derivative d).comp Y) B c) ∨
    (∀ B, chart W B → forest W Y B (c+f₀+1))

/-- Every full-row-rank R and right-hand side H admit these coordinates. -/
def CoordinatesExist : Prop :=
  ∀ {L E I : Type} [Fintype L] (R : Matrix L E (ZMod 2)) (H : Matrix L I (ZMod 2)),
    LinearIndependent (ZMod 2) R.row →
    ∃ Y, LinearMap.comp Y R.vecMulLinear = H.vecMulLinear

/-- A finite primal–dual annulus, with d+1 outer contacts in cyclic order,
rooted paths and at least (d+3)(h+1) nested separating cycles. -/
def Annulus {I V : Type} [Fintype I] [Fintype V] {d : ℕ}
    (a b : I → V) (p : Fin (d+1) → V) (h : ℕ) : Prop :=
  ∃ (F : Type) (_ : Fintype F) (n k : ℕ) (y : Fin (n+1) → V)
    (c e : I → F) (q : Fin (d+1) → F) (r : Fin (n+1) → F) (A : Fin k → Set V),
    Angular.Atlas a b p y c e q r ∧ Journey.Nest a b p (Set.range y) A ∧
    (∀ i, Angular.fence a b c e q r (A i)) ∧ Journey.Paths a b p (Set.range y) ∧
    (d+3)*(h+1) ≤ k

/-- A graph reading with the equation R w = H u(a). -/
def Equations {L E I V : Type} [Fintype E] {d : ℕ} (R : Matrix L E (ZMod 2))
    (H : Matrix L (Fin (d+1)) (ZMod 2)) (a b : I → V) (p : Fin (d+1) → V)
    (U : Space (E ⊕ I)) : Prop :=
  ∀ z, z ∈ U ↔ ∃ (w : Bits E) (x : Bits V), R *ᵥ w = H *ᵥ cyclic d (x ∘ p) ∧
    z = Sum.elim w (Clique.cuts a b x)

/-- Part (3), rooted grid minor. The grid has side m+2, so p = m+1.
The order embedding chooses any 4p gaps in their induced cyclic order.
Each label of the minor must come from a distinct original label. -/
def RootedGrid : Prop :=
  ∀ {I V E L : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype L] {d m : ℕ}
    (a b : I → V) (p : Fin (d+1) → V), 2 ≤ m → 4*(m+1) ≤ d+1 → Annulus a b p (m+1) →
    ∀ (R : Matrix L E (ZMod 2)) (H : Matrix L (Fin (d+1)) (ZMod 2))
      (Y : Bits E →ₗ[ZMod 2] Bits (Fin (d+1))) (U : Space (E ⊕ I)),
    Y.comp R.vecMulLinear = H.vecMulLinear → Equations R H a b p U →
    ∀ (B : Set E) (v : E → Bits E), IdentityRows (LinearMap.range R.vecMulLinear) B v →
    ∀ j : Rim m ↪o Fin (d+1), ∃ Z, HasMinor U Z ∧
      Readout.presents Z (around (CyclicTest.select (fun i : B ↦ Y (v i.val)) j))

/-- Part (3), a common bound for perimeter readings and spoked grids. -/
def GridBound : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ},
    (∀ P : J → Bits (Rim n), Readout.limited (around P) k → good (n := 4*n+3) P b) ∧
    (∀ M : J → Bits (Fin (n+1)), Readout.limited (wheel M) k → editRows M Set.univ b)

/-- Lemma 3.24. -/
def InterpolationAndGrids : Prop :=
  (TripleExclusion ∧ CyclicTest.SampleBoth) ∧ (CoordinatesExist ∧ BasisInterpolation) ∧
  RootedGrid ∧ GridBound

end Boundary

end GroupOptimization.GeneralDeltaIP.Paper.S3
