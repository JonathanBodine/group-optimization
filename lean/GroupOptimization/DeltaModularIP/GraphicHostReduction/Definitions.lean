import Challenges.DeltaModularIP.Shared.Blocks
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.PortMinor.PortExport
import GroupOptimization.DeltaModularIP.Shared.ProgramBounds

/-!
# Appendix F. Proof of the graphic host reduction

Columns of the host are numbered without repetitions. Subsets of the host are sets of
these labels. All spans, changes of coordinates and relations are over ℚ.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

namespace GraphicHost

variable {p n d h : ℕ}

variable {m : ℕ}

/-- Definition F.2(a,b). The injection ω and the simple TU host in ℚᵈ, including an
anchor for each pair of terminals. The h columns enumerate the vectors of 𝒞. -/
structure Host (m : ℕ) where
  d : ℕ
  ω : zeroSum m →ₗ[ℚ] (Fin d → ℚ)
  injective : Function.Injective ω
  h : ℕ
  C : Matrix (Fin d) (Fin h) ℤ
  nonzero : ∀ c, C.col c ≠ 0
  simple : Pairwise fun a b ↦ ¬ Parallel ((overQ C).col a) ((overQ C).col b)
  units : UnitColumns C
  tu : TU C
  anchor : ∀ j k : Fin m, j < k → Fin h
  anchored : ∀ j k (hjk : j < k), let a := (overQ C).col (anchor j k hjk)
    ω (difference j k) = a ∨ ω (difference j k) = -a

/-- Definition F.2(c). One nonempty site, with the private identity columns B, export
matrix P̂ and assigned set T. Equation (F.2) constrains exports on all circuits. -/
structure Site (n : ℕ) (H : Host m) where
  F : Finset (Fin n)
  nonempty : F.Nonempty
  r : ℕ
  M : Matrix (Fin r) F ℤ
  B : Fin r ↪ F
  tu : TU M
  identity : M.submatrix id B = 1
  P : Matrix (Fin H.d) F ℤ
  zeroOn : ∀ i, P.col (B i) = 0
  T : Finset (Fin H.h)
  assigned : T.card ≤ 1 ∨ Triangle H.C T
  exports : ∀ z, Circuit (kernel M) z →
    P *ᵥ z = 0 ∨ ∃ c ∈ T, P *ᵥ z = H.C.col c ∨ P *ᵥ z = -H.C.col c

/-- Definition F.2(d). Restrict x to each site. Its private equations must hold and
the sum of exports must equal ω(ξ). -/
def relation {s : ℕ} (H : Host m) (site : Fin s → Site n H)
    (x : Fin n → ℚ) (ξ : zeroSum m) : Prop :=
  let xF := fun j (f : (site j).F) ↦ x f.val
  (∀ j, xF j ∈ kernel (site j).M) ∧ ∑ j, overQ (site j).P *ᵥ xF j = H.ω ξ

/-- Definition F.2 (Configurations). The new columns E′₀ follow Eᵢ. The sites partition
all columns, and setting E′₀ to zero recovers exactly the allowed pairs of the block. -/
structure Configuration (b : Block) where
  newCols : ℕ
  H : Host b.m
  s : ℕ
  site : Fin s → Site (b.size + newCols) H
  partition : ∀ f, ∃! j, f ∈ (site j).F
  recovers : ∀ x ξ, relation H site (Fin.append x 0) ξ ↔ (x, ξ) ∈ b.allowedPairs

/-- Definition F.2(b). Encode 𝒞 and its anchors. For j < k the accompanying sign bit
is true for +âⱼₖ. These signed images of eⱼ − eₖ determine ω on the trace space. -/
def Host.input (H : Host m) : Value :=
  .pair (.idx H.h) (.pair (.integerMatrix H.C) (.vec m fun j ↦ .vec m fun k ↦
    if hjk : j < k then
      let c := H.anchor j k hjk
      .pair (.idx c.val) (.bit (decide (H.ω (difference j k) = (overQ H.C).col c)))
    else .bit false))

/-- Definition F.2(c). A site gives its column mask, matrices in increasing column
order, ordered identity labels in the full column set and assigned host mask. -/
def Site.encode {H : Host m} (F : Site n H) : Value :=
  let order := F.F.orderIsoOfFin rfl
  .pair (.mask F.F) (.pair (.integerMatrix (F.M.submatrix id order))
    (.pair (.vec F.r fun i ↦ .idx (F.B i).val.val)
      (.pair (.integerMatrix (F.P.submatrix id order)) (.mask F.T))))

/-- Lemmas F.3 and F.6. A configuration records Eᵢ and E′₀ by their sizes, followed
by the host and every site. The defining properties are promises. -/
def Configuration.encode {b : Block} (K : Configuration b) : Value :=
  .pair (.pair (.idx b.size) (.idx K.newCols))
    (.pair K.H.input (.vec K.s fun j ↦ (K.site j).encode))

/-- Appendix F.3. Rational span of the vectors labelled by X. -/
def spanOf (C : Matrix (Fin d) (Fin h) ℚ) (X : Finset (Fin h)) : RationalSpace (Fin d) :=
  Submodule.span ℚ (C.col '' (X : Set (Fin h)))

/-- Appendix F.3. Rank of the selected set of vectors. -/
def rankOf (C : Matrix (Fin d) (Fin h) ℚ) (X : Finset (Fin h)) : ℕ :=
  finrank ℚ (spanOf C X)

/-- Appendix F.3. The second side Y is Xᶜ. Connectivity is the dimension of the
intersection of the spans. Both ranks must be at least k + 1. -/
def Separation (C : Matrix (Fin d) (Fin h) ℚ) (k : ℕ) (X : Finset (Fin h)) : Prop :=
  finrank ℚ ↥(spanOf C X ⊓ spanOf C Xᶜ) = k ∧
    k + 1 ≤ rankOf C X ∧ k + 1 ≤ rankOf C Xᶜ

/-- Lemma F.4. No partition is a separation of smaller order. -/
def NoneBelow (C : Matrix (Fin d) (Fin h) ℚ) (k : ℕ) : Prop :=
  ∀ l < k, ∀ X, ¬ Separation C l X

/-- Lemma F.4. Read each rational vector as a column of numerators and positive
denominators. The two vector lengths specify h and d when h is positive. -/
def vectors (A : Fin h → IP.Fractions d) : Matrix (Fin d) (Fin h) ℚ :=
  Matrix.of fun i j ↦ (A j).val i

/-- Equation (F.3). With an independent (k + 1)-set O fixed, take the rank modulo
its span. The choices Oₓ and Oᵧ give r₁ and r₂. -/
def contractedRank (C : Matrix (Fin d) (Fin h) ℚ) (O J : Finset (Fin h)) : ℕ :=
  rankOf C (J ∪ O) - O.card

/-- Lemma F.5. Name the two sides separately to apply the same definitions to both. -/
inductive Side
  | X
  | Y

/-- Lemma F.5. The labels of the indicated side of (X, Xᶜ). -/
def Side.labels (Z : Side) (X : Finset (Fin h)) : Finset (Fin h) :=
  match Z with
  | .X => X
  | .Y => Xᶜ

variable {H : Host m} {X : Finset (Fin H.h)} {ν : ℕ}

/-- Lemmas F.5 and F.6. A separation of least order, at most two. -/
def LeastSeparation (H : Host m) (ν : ℕ) (X : Finset (Fin H.h)) : Prop :=
  ν ≤ 2 ∧ Separation (overQ H.C) ν X ∧ NoneBelow (overQ H.C) ν

/-- Lemma F.5. The separator space Uₓᵧ. -/
def shared (H : Host m) (X : Finset (Fin H.h)) : RationalSpace (Fin H.d) :=
  spanOf (overQ H.C) X ⊓ spanOf (overQ H.C) Xᶜ

/-- Lemma F.5(i). All anchors lie in the span of the designated set. -/
def SpansAnchors (H : Host m) (X : Finset (Fin H.h)) : Prop :=
  ∀ j k hjk, (overQ H.C).col (H.anchor j k hjk) ∈ spanOf (overQ H.C) X

/-- Lemma F.5(ii). The number of coordinates private to Z. -/
def privateSize (H : Host m) (X : Finset (Fin H.h)) (ν : ℕ) (Z : Side) : ℕ :=
  rankOf (overQ H.C) (Z.labels X) - ν

/-- Lemma F.5(ii). Indices for the three groups of columns of the new basis. -/
abbrev Parts (H : Host m) (X : Finset (Fin H.h)) (ν : ℕ) :=
  (Σ Z : Side, Fin (privateSize H X ν Z)) ⊕ Fin ν

/-- Lemma F.5(ii). The embeddings enumerate Iₓ, Iᵧ and J. The bijection pos locates
these three groups in the integral basis matrix Q, using wⱼ in place of Jⱼ. -/
structure Coordinates (H : Host m) (X : Finset (Fin H.h)) (ν : ℕ) where
  I : ∀ Z, Fin (privateSize H X ν Z) ↪ Fin H.h
  inside : ∀ Z i, I Z i ∈ Z.labels X
  J : Fin ν ↪ Fin H.h
  inX : ∀ j, J j ∈ X
  w : Fin ν → Fin H.d → ℚ
  inShared : ∀ j, w j ∈ shared H X
  Q : Matrix (Fin H.d) (Fin H.d) ℤ
  det : IsUnit Q.det
  pos : Parts H X ν ≃ Fin H.d
  privateCols : ∀ Z i, Q.col (pos (.inl ⟨Z, i⟩)) = H.C.col (I Z i)
  sharedCols : ∀ j, (overQ Q).col (pos (.inr j)) = w j
  splits : ∀ Z,
    let V := Submodule.span ℚ (Set.range ((overQ H.C).col ∘ I Z))
    spanOf (overQ H.C) (Z.labels X) = V ⊔ shared H X ∧ Disjoint V (shared H X)
  residual : ∀ j, (overQ H.C).col (J j) - w j ∈
    Submodule.span ℚ (Set.range ((overQ H.C).col ∘ I .X))

namespace Coordinates

variable (D : Coordinates H X ν)

/-- Lemma F.5(iii). Coordinates of u along I_Z. -/
def part (Z : Side) (u : Fin H.d → ℚ) : Fin (privateSize H X ν Z) → ℚ :=
  fun i ↦ ((overQ D.Q)⁻¹ *ᵥ u) (D.pos (.inl ⟨Z, i⟩))

/-- Lemma F.5(iii). Coordinates uₓᵧ along the wⱼ. -/
def common (u : Fin H.d → ℚ) : Fin ν → ℚ :=
  fun j ↦ ((overQ D.Q)⁻¹ *ᵥ u) (D.pos (.inr j))

/-- Lemma F.5(iii). The set Tₓᵧ is the empty set, the singleton or the two basis
vectors together with w₁ + η w₂. Index 0 is the first vector in the order of J. -/
def separatorColumns (η : ℤˣ) : List (Fin H.d → ℚ) :=
  let W := List.ofFn D.w
  if ν = 2 then
    W ++ [∑ j, if j.val = 0 then D.w j else ((η : ℤ) : ℚ) • D.w j]
  else W

/-- Lemma F.5(iii). The set of the listed separator vectors. -/
def T (η : ℤˣ) : Finset (Fin H.d → ℚ) := (D.separatorColumns η).toFinset

/-- Lemma F.5(iii). Remove the coordinates private to the other side. -/
def onSide (Z : Side) (u : Fin H.d → ℚ) :=
  Sum.elim (D.part Z u) (D.common u)

/-- Lemma F.5(iii). Columns of X⁺ or Y⁺, indexed by the union of Z and Tₓᵧ. -/
def plus (Z : Side) (η : ℤˣ) :=
  let U := (Z.labels X).image (overQ H.C).col ∪ D.T η
  Matrix.of fun i (u : U) ↦ D.onSide Z u.val i

/-- Lemma F.5(iii,iv). Both augmented matrices are TU with their unit vectors,
and Tₓᵧ represents every host vector in the intersection up to sign. -/
def Separator (η : ℤˣ) : Prop :=
  (∀ w ∈ D.T η, w ∈ shared H X) ∧
  (∀ Z, (D.plus Z η).IsTotallyUnimodular ∧ UnitColumns (D.plus Z η)) ∧
  ∀ c, (overQ H.C).col c ∈ shared H X →
    (overQ H.C).col c ∈ D.T η ∨ -(overQ H.C).col c ∈ D.T η

/-- Lemma F.5. Record I_Z with the positions of its columns in Q. -/
def privateOutput (Z : Side) : Value :=
  .vec (privateSize H X ν Z) fun i ↦
    .pair (.idx (D.I Z i).val) (.idx (D.pos (.inl ⟨Z, i⟩)).val)

/-- Lemma F.5(iii). Output the columns of Z⁺ in private and shared coordinates.
List Z in label order, then give the columns of Tₓᵧ, repeating any common column. -/
def plusOutput (Z : Side) (η : ℤˣ) : Value :=
  let col := fun u ↦ Value.pair (.rats (D.part Z u)) (.rats (D.common u))
  let labels := Z.labels X
  .pair (.vec labels.card fun i ↦ col ((overQ H.C).col (labels.orderEmbOfFin rfl i)))
    (.ofList col (D.separatorColumns η))

/-- Lemma F.5. Output the side spanning the anchors, the indexed basis, the sign,
the vectors of Tₓᵧ, and both augmented matrices. All coordinates are integral since
Q is unimodular and the wⱼ are columns of Q. -/
def encode (η : ℤˣ) : Value :=
  let J := Value.vec ν fun j ↦ .pair (.idx (D.J j).val) (.idx (D.pos (.inr j)).val)
  let basis := Value.pair (.integerMatrix D.Q)
    (.pair (.pair (D.privateOutput .X) (D.privateOutput .Y)) J)
  let sep := Value.pair (.bit (decide (η = 1))) (.ofList .rats (D.separatorColumns η))
  .pair (.bit (decide (SpansAnchors H X))) (.pair basis
    (.pair sep (.pair (D.plusOutput .X η) (D.plusOutput .Y η))))

/-- Proof of Lemma F.5. The matrix of the private coordinates of all columns of Z. -/
def privateMatrix (Z : Side) :=
  Matrix.of fun i (c : Z.labels X) ↦ D.part Z ((overQ H.C).col c.val) i

/-- Proof of Lemma F.5, before Claim 1. A private basis B of Z is a selection of
|I_Z| vectors with nonsingular matrix B_Z of private coordinates. -/
structure PrivateBasis (Z : Side) where
  B : Fin (privateSize H X ν Z) ↪ ↥(Z.labels X)
  nonsingular : ((D.privateMatrix Z).submatrix id B).det ≠ 0

variable {D} {Z : Side}

/-- Proof of Lemma F.5. The square matrix B_Z. -/
def PrivateBasis.matrix (B : D.PrivateBasis Z) := (D.privateMatrix Z).submatrix id B.B

/-- Proof of Lemma F.5. Clear the Z-coordinates of c against B to obtain ρ_B(c). -/
def PrivateBasis.ρ (B : D.PrivateBasis Z) (c : Z.labels X) : Fin H.d → ℚ :=
  let θ := B.matrix⁻¹ *ᵥ (D.privateMatrix Z).col c
  (overQ H.C).col c.val - ∑ i, θ i • (overQ H.C).col (B.B i).val

/-- Claims 2 and 3 in Lemma F.5. Residuals on Z over all its private bases. -/
def residuals (D : Coordinates H X ν) (Z : Side) : Set (Fin H.d → ℚ) :=
  {u | ∃ B : D.PrivateBasis Z, ∃ c, B.ρ c = u}

end Coordinates

/-- Lemma F.6 (Absorption). A single bijection identifies the new host rows with the Y and
XY coordinates. In these coordinates the host has one column per direction of Y ∪ Tₓᵧ, and
the new terminal map sends each trace ξ to the Y and XY coordinates of ω(ξ). -/
def RemainingDirections (D : Coordinates H X ν) (η : ℤˣ) (H' : Host m) : Prop :=
  let U := ((Xᶜ : Finset (Fin H.h)).image (overQ H.C).col ∪ D.T η)
  ∃ e : (Fin (privateSize H X ν .Y) ⊕ Fin ν) ≃ Fin H'.d,
    let represents := fun c u ↦ Parallel ((overQ H'.C).col c ∘ e) (D.onSide .Y u)
    (∀ ξ, (H'.ω ξ) ∘ e = D.onSide .Y (H.ω ξ)) ∧
    (∀ c, ∃ u ∈ U, represents c u) ∧ ∀ u ∈ U, ∃! c, represents c u

/-- Lemma F.6. Entries of the host, all private matrices and all exports are 0 or ±1. -/
def Configuration.Ternary {b : Block} (K : Configuration b) : Prop :=
  (∀ i c, K.H.C i c ∈ Set.range SignType.cast) ∧
    ∀ j, (∀ i f, (K.site j).M i f ∈ Set.range SignType.cast) ∧
      ∀ i f, (K.site j).P i f ∈ Set.range SignType.cast

/-- Lemma F.6. Dimension sum of the displayed configuration, including the site rows. -/
def Configuration.size {b : Block} (K : Configuration b) : ℕ :=
  b.size + K.newCols + b.m + K.H.d + K.H.h + K.s + ∑ j, (K.site j).r

variable {v : ℕ}

/-- Lemma F.7. The incidence vector χₑ has +1 at the tail and −1 at the head. -/
def χ (Γ : ArcEndpoints (Fin v) (Fin h)) (a : Fin h) : Fin v → ℚ :=
  Pi.single (Γ.tail a) 1 - Pi.single (Γ.head a) 1

/-- Lemma F.7. The unordered ends of an arc. This forgets the orientation only. -/
def ends (Γ : ArcEndpoints (Fin v) (Fin h)) (a : Fin h) : Sym2 (Fin v) :=
  s(Γ.tail a, Γ.head a)

/-- Lemma F.7. The permutation e is the bijection from host labels to arc labels.
The columns of Υ are integral since they are images of unit columns of the host. -/
structure GraphicRealization (H : Host m) where
  v : ℕ
  Γ : ArcEndpoints (Fin v) (Fin H.h)
  connected : Γ.Connected
  loopless : Γ.Loopless
  simple : Function.Injective (ends Γ)
  e : Equiv.Perm (Fin H.h)
  Υ : Matrix (Fin v) (Fin H.d) ℚ
  injective : Function.Injective Υ.mulVecLin
  incidence : ∀ c, Υ *ᵥ (overQ H.C).col c = χ Γ (e c)
  π : Fin m ↪ Fin v
  traces : ∀ ξ : zeroSum m, Υ *ᵥ H.ω ξ = ∑ j, ξ.val j • Pi.single (π j) (1 : ℚ)
  triangles : ∀ T, Triangle H.C T → ∃ a : Fin 3 ↪ Fin v,
    T.image (ends Γ ∘ e) = {s(a 0, a 1), s(a 1, a 2), s(a 2, a 0)}

/-- Lemma F.7. Output all vertices, ordered arc ends, the bijection, the matrix of Υ
and the list of images of the terminals. -/
def GraphicRealization.encode (G : GraphicRealization H) : Value :=
  let arcs := Value.vec H.h fun a ↦ .endpoints (G.Γ.tail a, G.Γ.head a)
  .pair (.idx G.v) (.pair arcs (.pair (.vec H.h fun c ↦ .idx (G.e c).val)
    (.pair (.vec G.v fun u ↦ .rats (G.Υ u)) (.vec m fun j ↦ .idx (G.π j).val))))

/-- Equation (F.4). The underlying graph of Γ₀ − A keeps all vertices, including
the isolated ones. -/
def deleteArcs (Γ₀ : ArcEndpoints (Fin v) (Fin h)) (A : Finset (Fin h)) :
    SimpleGraph (Fin v) :=
  SimpleGraph.fromRel fun u w ↦ ∃ c ∉ A, Γ₀.tail c = u ∧ Γ₀.head c = w

/-- Equation (F.4). The rational kernel vectors supported in A. -/
def supportedKernel (H : Host m) (A : Finset (Fin H.h)) : RationalSpace (Fin H.h) :=
  kernel H.C ⊓ LinearMap.ker (read ℚ (Subtype.val : ↥(Aᶜ) → Fin H.h))

end GraphicHost
open GraphicHost

section

open Shared.PortMinor Function

variable {p n : ℕ} {M : Matrix (Fin p) (Fin n) ℤ}

theorem propertiesOfTUMatrices_aux_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) : (overQ A).det = (A.det : ℚ) :=
  ((Int.castRingHom ℚ).map_det A).symm

theorem propertiesOfTUMatrices_aux_basis (B : Fin p → Fin n) :
    basisAt (overQ M) B ↔ ColumnBasis M B := by
  change (overQ (M.submatrix id B)).det ≠ 0 ↔ _
  rw [propertiesOfTUMatrices_aux_det, Int.cast_ne_zero]
  rfl

end
end GroupOptimization.DeltaModularIP
end
