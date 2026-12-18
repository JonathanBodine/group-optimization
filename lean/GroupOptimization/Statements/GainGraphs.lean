module

public import GroupOptimization.Statements.DirectedPaths
public import Challenges.GroupConstrainedIP.GainGraphs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace GroupOptimization.GainGraphs

open scoped BigOperators Classical Pointwise

universe u v w z

variable {V E G : Type*}

abbrev GainMultidigraph.src (D : GainMultidigraph V E G) := D.tail
abbrev GainMultidigraph.dst (D : GainMultidigraph V E G) := D.head

def GainMultidigraph.digraph (D : GainMultidigraph V E G) : Digraph V where
  Adj u v := ∃ e, D.tail e = u ∧ D.head e = v

variable {D : GainMultidigraph V E G}

def gainSpectrum [AddCommGroup G] (D : GainMultidigraph V E G) : Set G :=
  {g | ∃ P : CyclePacking D, P.totalGain = g}

def switched [AddCommGroup G] (D : GainMultidigraph V E G) (h : V → G) :
    GainMultidigraph V E G :=
  { D with gain := fun e ↦ D.gain e + h (D.tail e) - h (D.head e) }

/-- Switching telescopes on walks. If all cycle gains belong to `K`, a
single potential puts every arc internal to any strong component in `K`. -/
def SwitchingLaw [AddCommGroup G] (D : GainMultidigraph V E G) : Prop :=
  (∀ h : V → G,
    (∀ W : Walk D, (W.arcs.map (switched D h).gain).sum = W.gain + h W.start - h W.finish) ∧
    gainSpectrum (switched D h) = gainSpectrum D) ∧
  ∀ K : AddSubgroup G, (∀ C : SimpleCycle D, C.gain ∈ K) → ∃ h : V → G,
    ∀ e, D.tail e ∈ DirectedPaths.scc D.digraph (D.head e) → (switched D h).gain e ∈ K

/-- The differences generating the subgroup are taken within one summand. -/
def GeneratesByDifferences [AddCommGroup G] (S : Finset G) : Prop :=
  AddSubgroup.closure {g | ∃ x ∈ S, ∃ y ∈ S, g = x - y} = ⊤

/-- Apply this in the finite group `K` itself. Each summand grows a
nonempty proper set; `|K| - 1` summands suffice to realize every element. -/
def SumsetLaw (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  (∀ T S : Finset G, T.Nonempty → T ≠ Finset.univ → S.Nonempty →
    GeneratesByDifferences S → T.card < (T + S).card) ∧
  ∀ S : Fin (Fintype.card G - 1) → Finset G,
    (∀ i, (S i).Nonempty ∧ GeneratesByDifferences (S i)) →
    ∀ g : G, ∃ x : Fin (Fintype.card G - 1) → G, (∀ i, x i ∈ S i) ∧ ∑ i, x i = g

/-- The paths and cycles together are vertex-disjoint. A linkage of order
zero leaves just the ordinary cycle packing. -/
structure PathCycleFamily (D : GainMultidigraph V E G) (k : ℕ) where
  linkage : ArcLinkage D k
  packing : CyclePacking D
  disjoint : ∀ i, ∀ C ∈ packing.cycles, ∀ u ∈ (linkage.path i).toWalk.verts, u ∉ C.verts

def PathCycleFamily.totalGain [AddCommGroup G] {k : ℕ} (F : PathCycleFamily D k) : G :=
  (∑ i, (F.linkage.path i).toWalk.gain) + F.packing.totalGain

/-- The exterior has no arc into an input or out of an output. This applies
to the original arcs, before adjoining one fresh loop per vertex. -/
def ExteriorPorts (D : GainMultidigraph V E G) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ e, D.head e ∉ A ∧ D.tail e ∉ B

/-- Exterior path-and-cycle families of order at most `l` omit the entire
coset of `q`. Here `q` is an element of the original group. -/
def ExteriorOmits [AddCommGroup G] (D : GainMultidigraph V E G) (A B : Finset V)
    (l : ℕ) (K : AddSubgroup G) (q : G) : Prop :=
  ∀ k ≤ l, ∀ F : PathCycleFamily D k, F.linkage.starts ⊆ A → F.linkage.ends ⊆ B →
    F.totalGain - q ∉ K

/-- An interior return realizes every `g ∈ K` with the specified terminal
sets, including both empty sets. The pairing is chosen by the linkage. -/
def RealizesReturns [AddCommGroup G] (R : GainMultidigraph V E G) (A B : Finset V)
    (l : ℕ) (K : AddSubgroup G) : Prop :=
  ∀ I ⊆ A, ∀ J ⊆ B, I.card = J.card → I.card ≤ l → ∀ g ∈ K,
    ∃ F : PathCycleFamily R I.card,
      F.linkage.starts = J ∧ F.linkage.ends = I ∧ F.totalGain = g

def combineArcs {E' : Type*} (D : GainMultidigraph V E G) (R : GainMultidigraph V E' G) :
    GainMultidigraph V (E ⊕ E') G where
  tail := Sum.elim D.tail R.tail
  head := Sum.elim D.head R.head
  gain := Sum.elim D.gain R.gain

def incidentVerts (D : GainMultidigraph V E G) : Set V := Set.range D.tail ∪ Set.range D.head

/-- Closing exterior families by returns yields a packing of the combined
graph. The two arc sets can share vertices only at ports. -/
def OmissionFromReturns [AddCommGroup G] (D : GainMultidigraph V E G) (A B : Finset V)
    (l : ℕ) (K : AddSubgroup G) : Prop :=
  ∀ (E' : Type v) [Fintype E'] (R : GainMultidigraph V E' G),
    incidentVerts D ∩ incidentVerts R ⊆ (↑A : Set V) ∪ ↑B →
    RealizesReturns R A B l K → ∀ q ∉ gainSpectrum (combineArcs D R),
      ExteriorOmits D A B l K q

section Characters

variable [AddCommGroup G]

abbrev Character (K : AddSubgroup G) := AddChar (G ⧸ K) ℂ

/-- Evaluate the character on the coset of an original gain. -/
def charValue (K : AddSubgroup G) (χ : Character K) (g : G) : ℂ :=
  χ (QuotientAddGroup.mk' K g)

/-- The kernel is pulled back to a subgroup of the original gain group. -/
def characterKernel (K : AddSubgroup G) (χ : Character K) : AddSubgroup G :=
  (χ.compAddMonoidHom (QuotientAddGroup.mk' K)).toAddMonoidHom.ker

def CharacterLaw [Fintype G] (K : AddSubgroup G) : Prop :=
  Fintype.card (Character K) = Fintype.card (G ⧸ K) ∧
  (∀ z : G ⧸ K, (∑ χ : Character K, χ z) = if z = 0 then (Fintype.card (G ⧸ K) : ℂ) else 0) ∧
  ∀ χ : Character K, χ ≠ 1 → K ≤ characterKernel K χ ∧ characterKernel K χ ≠ ⊤

end Characters

/-- `inl e` is an original exterior arc. `inr u` is the new zero-gain loop
at `u`, distinct even from any original loops at `u`. -/
def withLoops [Zero G] (D : GainMultidigraph V E G) : GainMultidigraph V (E ⊕ V) G where
  tail := Sum.elim D.tail id
  head := Sum.elim D.head id
  gain := Sum.elim D.gain (fun _ ↦ 0)

abbrev ArcPoly (V E : Type*) := MvPolynomial (E ⊕ V) ℂ

abbrev ArcField (V E : Type*) := FractionRing (ArcPoly V E)

def fieldConst (V E : Type*) (z : ℂ) : ArcField V E :=
  algebraMap (ArcPoly V E) (ArcField V E) (MvPolynomial.C z)

section Matrices

variable [AddCommGroup G] [Fintype V] [Fintype E]

/-- The polynomial matrix `Dχ = I - Mχ`. Each original arc and each
auxiliary loop has its own indeterminate. Parallel contributions add. -/
def polynomialMatrix (D : GainMultidigraph V E G) (K : AddSubgroup G) (χ : Character K) :
    Matrix V V (ArcPoly V E) :=
  let H := withLoops D
  1 - Matrix.of fun u v ↦ ∑ e : E ⊕ V,
    if H.tail e = u ∧ H.head e = v then
      MvPolynomial.X e * MvPolynomial.C (charValue K χ (H.gain e)) else 0

def fieldMatrix (D : GainMultidigraph V E G) (K : AddSubgroup G) (χ : Character K) :
    Matrix V V (ArcField V E) :=
  (polynomialMatrix D K χ).map (algebraMap (ArcPoly V E) (ArcField V E))

def transfer (D : GainMultidigraph V E G) (K : AddSubgroup G) (χ : Character K) :
    Matrix V V (ArcField V E) := (fieldMatrix D K χ)⁻¹

/-- `Lχ` is the rectangular submatrix of `Tχ` on input rows and output
columns. A port index has type `↥A` or `↥B`. -/
def portMatrix (D : GainMultidigraph V E G) (K : AddSubgroup G) (χ : Character K)
    (A B : Finset V) : Matrix A B (ArcField V E) :=
  (transfer D K χ).submatrix Subtype.val Subtype.val

def rankDifference (D : GainMultidigraph V E G) (K : AddSubgroup G) (χ : Character K)
    (A B : Finset V) : Matrix A B (ArcField V E) :=
  portMatrix D K 1 A B - portMatrix D K χ A B

/-- Unit columns selected in the order of the tuple `j`. -/
def unitColumns (V E : Type*) {k : ℕ} (j : Fin k → V) : Matrix V (Fin k) (ArcField V E) :=
  Matrix.of fun v b ↦ if v = j b then 1 else 0

/-- Border by columns for `j` on the right and rows for `i` below.
The Schur corner is `-Tχ[i,j]`, accounting for the sign in every order. -/
def SchurMinors (D : GainMultidigraph V E G) (K : AddSubgroup G) : Prop :=
  ∀ χ : Character K,
    (polynomialMatrix D K χ).map (MvPolynomial.eval (0 : E ⊕ V → ℂ)) = 1 ∧
    (fieldMatrix D K χ).det ≠ 0 ∧
    ∀ (k : ℕ) (i j : Fin k ↪ V),
      (Matrix.fromBlocks (fieldMatrix D K χ) (unitColumns V E j)
        (unitColumns V E i).transpose 0).det =
        (-1 : ArcField V E) ^ k * (fieldMatrix D K χ).det *
          ((transfer D K χ).submatrix i j).det

/-- Character-weighted minor equation for every pair of ordered tuples of
distinct ports of the same length. At order zero the minor equals one. -/
def WeightedMinors [Fintype G] (D : GainMultidigraph V E G) (K : AddSubgroup G)
    (A B : Finset V) (q : G) : Prop :=
  ∀ k ≤ Fintype.card (G ⧸ K) - 1, ∀ (i : Fin k ↪ A) (j : Fin k ↪ B),
    (∑ χ : Character K, fieldConst V E (charValue K χ (-q)) * (fieldMatrix D K χ).det *
      ((portMatrix D K χ A B).submatrix i j).det) = 0

/-- The evaluation `x*` is one precisely on the arcs of the paths in `U`.
All other original variables and all auxiliary-loop variables are zero. -/
def pathPoint {k : ℕ} (U : ArcLinkage D k) : E ⊕ V → ℂ
  | .inl e => if ∃ i, e ∈ (U.path i).arcs then 1 else 0
  | .inr _ => 0

/-- At `x*` the determinant is one. Indexing ends in their matched path
order makes the evaluated adjugate submatrix the identity (including at
order zero). Only polynomials are evaluated at this point. -/
def PathEvaluation (D : GainMultidigraph V E G) (K : AddSubgroup G) : Prop :=
  ∀ (k : ℕ) (U : ArcLinkage D k),
    let ev := MvPolynomial.eval (pathPoint U)
    let D₁ := polynomialMatrix D K 1
    let minor := D₁.adjugate.submatrix (fun i ↦ (U.path i).start) (fun j ↦ (U.path j).finish)
    ev D₁.det = 1 ∧ minor.map ev = 1 ∧ ev minor.det = 1

/-- The extension of each polynomial partial derivative to the fraction
field is a complex-linear derivation there. -/
abbrev Partials (V E : Type*) := (E ⊕ V) → Derivation ℂ (ArcField V E) (ArcField V E)

def LiftsPDeriv (δ : Partials V E) : Prop :=
  ∀ e f, δ e (algebraMap (ArcPoly V E) (ArcField V E) f) =
    algebraMap (ArcPoly V E) (ArcField V E) (MvPolynomial.pderiv e f)

/-- Differentiate the full inverse entrywise for each augmented arc. -/
def InverseDerivatives (D : GainMultidigraph V E G) (K : AddSubgroup G)
    (δ : Partials V E) : Prop :=
  ∀ (χ : Character K) (e : E ⊕ V),
    let T := transfer D K χ
    T.map (δ e) = -(T * ((fieldMatrix D K χ).map (δ e)) * T)

end Matrices

/-- The image of the `u`-column on the input coordinates under `P_A`. -/
def projectedColumn {A : Finset V} (P : Matrix A A (ArcField V E))
    (T : Matrix V V (ArcField V E)) (u : V) : A → ArcField V E :=
  P.mulVec fun a ↦ T a.val u

/-- Apply `P_B` to the transpose of the `u`-row on the output coordinates. -/
def projectedRow {B : Finset V} (P : Matrix B B (ArcField V E))
    (T : Matrix V V (ArcField V E)) (u : V) : B → ArcField V E :=
  P.mulVec fun b ↦ T u b.val

/-- Every indicated minor of order `r+1` is zero in the polynomial ring.
The two tuples can overlap, as can the terminal sets in the Menger cuts. -/
def VanishingAdjugateMinors [Fintype V] (D₁ : Matrix V V (ArcPoly V E)) (r : ℕ)
    (S T : Set V) : Prop :=
  ∀ i j : Fin (r + 1) ↪ V, (∀ b, i b ∈ S) → (∀ b, j b ∈ T) →
    (D₁.adjugate.submatrix i j).det = 0

def Separates (D : GainMultidigraph V E G) (S T : Set V) (X : Finset V) : Prop :=
  ∀ W : Walk D, W.start ∈ S → W.finish ∈ T → ¬ W.Avoids X

/-- WallAccess's exterior access condition at deletion budget `t`. Deletions
may hit the port sets and every vertex of a surviving walk avoids them. -/
def ExteriorAccess [AddCommGroup G] (D : GainMultidigraph V E G) (K : AddSubgroup G)
    (A B : Finset V) (t : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ t → ∀ M : AddSubgroup G, K ≤ M → M ≠ ⊤ →
    ∃ W : Walk D, W.start ∈ A ∧ W.finish ∈ B ∧ W.Avoids X ∧ W.gain ∉ M

section Cut

variable [AddCommGroup G] [Fintype V] [Fintype E]

/-- On surviving walks, the fresh zero-gain loops identify the two pairs
of nonzero factors up to reciprocal scalars. The same scalar at a vertex
works on every such walk. The ports normalize it to one, and multiplying
the arc equations puts the gain in the pulled-back character kernel. -/
def Telescoping (D : GainMultidigraph V E G) (K : AddSubgroup G) (χ : Character K)
    (A B : Finset V) (PA : Matrix A A (ArcField V E)) (PB : Matrix B B (ArcField V E))
    (X : Finset V) : Prop :=
  let p := fun η ↦ projectedColumn PA (transfer D K η)
  let s := fun η ↦ projectedRow PB (transfer D K η)
  ∃ scale : V → (ArcField V E)ˣ, ∀ W : Walk D,
    W.start ∈ A → W.finish ∈ B → W.Avoids X →
    (∀ u ∈ W.verts, p 1 u ≠ 0 ∧ s 1 u ≠ 0 ∧
      p χ u = (scale u : ArcField V E) • p 1 u ∧
      s χ u = ((scale u : ArcField V E)⁻¹) • s 1 u) ∧
    scale W.start = 1 ∧ scale W.finish = 1 ∧
    (∀ e ∈ W.arcs, (scale (D.head e) : ArcField V E) =
      fieldConst V E (charValue K χ (D.gain e)) * (scale (D.tail e) : ArcField V E)) ∧
    W.gain ∈ characterKernel K χ

/-- Factor the actual rank difference through `Fin r`. Square matrices
`PA, PB` represent the quotients by the column and row spaces via their
exact kernels. Partial derivatives act entrywise; the outer-product identity
includes each auxiliary loop. The adjugate minors and the two cuts use the
zero sets of these same projected columns and rows. -/
def RankCutCertificate (D : GainMultidigraph V E G) (K : AddSubgroup G) (χ : Character K)
    (A B : Finset V) (δ : Partials V E) (X₁ X₂ : Finset V) : Prop :=
  let Z := rankDifference D K χ A B
  let r := Z.rank
  let H := withLoops D
  ∃ (U : Matrix A (Fin r) (ArcField V E)) (N : Matrix (Fin r) B (ArcField V E))
    (PA : Matrix A A (ArcField V E)) (PB : Matrix B B (ArcField V E)),
    let p := fun η ↦ projectedColumn PA (transfer D K η)
    let s := fun η ↦ projectedRow PB (transfer D K η)
    let P : Set V := {u | p 1 u = 0}
    let S : Set V := {u | s 1 u = 0}
    Z = U * N ∧
    LinearMap.ker PA.mulVecLin = LinearMap.range U.mulVecLin ∧
    LinearMap.ker PB.mulVecLin = LinearMap.range N.transpose.mulVecLin ∧
    PA * U = 0 ∧ N * PB.transpose = 0 ∧
    (∀ e : E ⊕ V,
      Z.map (δ e) = U.map (δ e) * N + U * N.map (δ e) ∧
      PA * Z.map (δ e) * PB.transpose = 0 ∧
      Matrix.vecMulVec (p 1 (H.tail e)) (s 1 (H.head e)) =
        fieldConst V E (charValue K χ (H.gain e)) •
          Matrix.vecMulVec (p χ (H.tail e)) (s χ (H.head e))) ∧
    VanishingAdjugateMinors (polynomialMatrix D K 1) r A P ∧
    VanishingAdjugateMinors (polynomialMatrix D K 1) r S B ∧
    X₁.card ≤ r ∧ Separates D A P X₁ ∧ X₂.card ≤ r ∧ Separates D S B X₂ ∧
    Telescoping D K χ A B PA PB (X₁ ∪ X₂)

/-- For `d = |G/K|` the character-weighted identities through order
`l = d-1` force a nontrivial character with rank strictly below `l`.
The union of its two cuts traps every surviving walk in its kernel,
contradicting exterior access even at the larger budget `2 (|G| - 2)`. -/
def ExteriorCutLaw [Fintype G] (D : GainMultidigraph V E G) (K : AddSubgroup G)
    (A B : Finset V) (δ : Partials V E) : Prop :=
  let d := Fintype.card (G ⧸ K)
  let l := d - 1
  ∀ q : G,
    (ExteriorOmits D A B l K q → WeightedMinors D K A B q) ∧
    (WeightedMinors D K A B q → ∃ χ : Character K, χ ≠ 1 ∧
      (rankDifference D K χ A B).rank < l ∧
      ∃ X₁ X₂ : Finset V, RankCutCertificate D K χ A B δ X₁ X₂ ∧
        (X₁ ∪ X₂).card ≤ 2 * (d - 2) ∧
        ∀ W : Walk D, W.start ∈ A → W.finish ∈ B → W.Avoids (X₁ ∪ X₂) →
          W.gain ∈ characterKernel K χ) ∧
    (ExteriorOmits D A B l K q → ¬ ExteriorAccess D K A B (2 * (Fintype.card G - 2)))

end Cut

end GroupOptimization.GainGraphs

end
