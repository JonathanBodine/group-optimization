module

public import Challenges.DeltaModularIP.Systems
public import Challenges.GroupConstrainedIP.GraphData
public import Challenges.DeltaModularIP.Shared.Blocks

/-!
# Appendix F. Proof of the graphic host reduction

Columns of the host are numbered without repetitions. Subsets of the host are sets of
these labels. All spans, changes of coordinates and relations are over ℚ.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

namespace GraphicHost

variable {p n d h : ℕ}

variable {m : ℕ}

/-- Definition F.2(a,b) (Configurations). The injection ω and the simple TU host in ℚᵈ, with
one anchor per terminal pair. The h columns enumerate the vectors of 𝒞. -/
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

/-- Definition F.2(c) (Configurations). A nonempty site with private identity columns B,
export matrix P̂ and assigned set T. The field `exports` imposes Equation (F.2) on circuits. -/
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

/-- Definition F.2(d) (Configurations). The restriction of x to each site must satisfy its
private equations, and the sum of exports must equal ω(ξ). -/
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

/-- Definition F.2(b) (Configurations). Encode 𝒞 and its anchors. For j < k the sign bit is true
for +âⱼₖ. These signed images of eⱼ − eₖ determine ω. Entries with j ≥ k are false padding bits. -/
def Host.input (H : Host m) : Value :=
  .pair (.idx H.h) (.pair (.integerMatrix H.C) (.vec m fun j ↦ .vec m fun k ↦
    if hjk : j < k then
      let c := H.anchor j k hjk
      .pair (.idx c.val) (.bit (decide (H.ω (difference j k) = (overQ H.C).col c)))
    else .bit false))

/-- Definition F.2(c) (Configurations). A site gives its column mask, matrices in increasing
column order, ordered identity labels in the full column set and assigned host mask. -/
def Site.encode {H : Host m} (F : Site n H) : Value :=
  let order := F.F.orderIsoOfFin rfl
  .pair (.mask F.F) (.pair (.integerMatrix (F.M.submatrix id order))
    (.pair (.vec F.r fun i ↦ .idx (F.B i).val.val)
      (.pair (.integerMatrix (F.P.submatrix id order)) (.mask F.T))))

/-- Lemmas F.3 (First configuration) and F.6 (Absorption). Encode the sizes of Eᵢ and E′₀, the
host and every site. Proof fields are omitted. Each output must satisfy Definition F.2. -/
def Configuration.encode {b : Block} (K : Configuration b) : Value :=
  .pair (.pair (.idx b.size) (.idx K.newCols))
    (.pair K.H.input (.vec K.s fun j ↦ (K.site j).encode))

/-- Appendix F, opening notation. The rational span ⟨X⟩ of the vectors labelled by X. -/
def spanOf (C : Matrix (Fin d) (Fin h) ℚ) (X : Finset (Fin h)) : RationalSpace (Fin d) :=
  Submodule.span ℚ (C.col '' (X : Set (Fin h)))

/-- Appendix F, opening notation. The rank of X is the dimension of ⟨X⟩ over ℚ. -/
def rankOf (C : Matrix (Fin d) (Fin h) ℚ) (X : Finset (Fin h)) : ℕ :=
  finrank ℚ (spanOf C X)

/-- Section F.3 (Finding separations). The second side Y is Xᶜ. The spans intersect in
dimension k, and both sides have rank at least k + 1. -/
def Separation (C : Matrix (Fin d) (Fin h) ℚ) (k : ℕ) (X : Finset (Fin h)) : Prop :=
  finrank ℚ ↥(spanOf C X ⊓ spanOf C Xᶜ) = k ∧
    k + 1 ≤ rankOf C X ∧ k + 1 ≤ rankOf C Xᶜ

/-- Lemma F.4 (Finding separations). No partition is a separation of order less than k. -/
def NoneBelow (C : Matrix (Fin d) (Fin h) ℚ) (k : ℕ) : Prop :=
  ∀ l < k, ∀ X, ¬ Separation C l X

/-- Lemma F.4 (Finding separations). Read each rational vector as a column of numerators
and positive denominators. The two vector lengths specify h and d when h is positive. -/
def vectors (A : Fin h → IP.Fractions d) : Matrix (Fin d) (Fin h) ℚ :=
  Matrix.of fun i j ↦ (A j).val i

/-- Equation (F.3) (Common independent sets). Take the rank of J modulo the span of the
independent (k + 1)-set O. The choices Oₓ and Oᵧ give r₁ and r₂. -/
def contractedRank (C : Matrix (Fin d) (Fin h) ℚ) (O J : Finset (Fin h)) : ℕ :=
  rankOf C (J ∪ O) - O.card

/-- Lemma F.5 (Coordinates at a separation). The two sides X and Y of the partition. -/
inductive Side
  | X
  | Y

/-- Lemma F.5 (Coordinates at a separation). The labels on side Z of (X, Xᶜ). -/
def Side.labels (Z : Side) (X : Finset (Fin h)) : Finset (Fin h) :=
  match Z with
  | .X => X
  | .Y => Xᶜ

variable {H : Host m} {X : Finset (Fin H.h)} {ν : ℕ}

/-- Lemmas F.5 (Coordinates at a separation) and F.6 (Absorption). The separation has
least order ν, with ν at most two. -/
def LeastSeparation (H : Host m) (ν : ℕ) (X : Finset (Fin H.h)) : Prop :=
  ν ≤ 2 ∧ Separation (overQ H.C) ν X ∧ NoneBelow (overQ H.C) ν

/-- Lemma F.5 (Coordinates at a separation). The common space Uₓᵧ = ⟨X⟩ ∩ ⟨Y⟩. -/
def shared (H : Host m) (X : Finset (Fin H.h)) : RationalSpace (Fin H.d) :=
  spanOf (overQ H.C) X ⊓ spanOf (overQ H.C) Xᶜ

/-- Lemma F.5(i) (Coordinates at a separation). All anchors lie in the span of X. -/
def SpansAnchors (H : Host m) (X : Finset (Fin H.h)) : Prop :=
  ∀ j k hjk, (overQ H.C).col (H.anchor j k hjk) ∈ spanOf (overQ H.C) X

/-- Lemma F.5(ii) (Coordinates at a separation). Side Z has rank(Z) − ν private coordinates. -/
def privateSize (H : Host m) (X : Finset (Fin H.h)) (ν : ℕ) (Z : Side) : ℕ :=
  rankOf (overQ H.C) (Z.labels X) - ν

/-- Lemma F.5(ii) (Coordinates at a separation). Indices for Iₓ, Iᵧ and the shared basis. -/
abbrev Parts (H : Host m) (X : Finset (Fin H.h)) (ν : ℕ) :=
  (Σ Z : Side, Fin (privateSize H X ν Z)) ⊕ Fin ν

/-- Lemma F.5(ii) (Coordinates at a separation). The embeddings enumerate Iₓ, Iᵧ and J.
The bijection pos locates these groups in the integral basis matrix Q, with wⱼ replacing Jⱼ. -/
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

/-- Lemma F.5(iii) (Coordinates at a separation). The private coordinates of u along I_Z. -/
def part (Z : Side) (u : Fin H.d → ℚ) : Fin (privateSize H X ν Z) → ℚ :=
  fun i ↦ ((overQ D.Q)⁻¹ *ᵥ u) (D.pos (.inl ⟨Z, i⟩))

/-- Lemma F.5(iii) (Coordinates at a separation). The shared coordinates uₓᵧ along the wⱼ. -/
def common (u : Fin H.d → ℚ) : Fin ν → ℚ :=
  fun j ↦ ((overQ D.Q)⁻¹ *ᵥ u) (D.pos (.inr j))

/-- Lemma F.5(iii) (Coordinates at a separation). List the ν shared basis vectors in the
order of J, starting at index 0. For ν = 2 append w₁ + η w₂. -/
def separatorColumns (η : ℤˣ) : List (Fin H.d → ℚ) :=
  let W := List.ofFn D.w
  if ν = 2 then
    W ++ [∑ j, if j.val = 0 then D.w j else ((η : ℤ) : ℚ) • D.w j]
  else W

/-- Lemma F.5(iii) (Coordinates at a separation). The set Tₓᵧ of listed separator vectors. -/
def T (η : ℤˣ) : Finset (Fin H.d → ℚ) := (D.separatorColumns η).toFinset

/-- Lemma F.5(iii) (Coordinates at a separation). Keep the private Z and shared coordinates. -/
def onSide (Z : Side) (u : Fin H.d → ℚ) :=
  Sum.elim (D.part Z u) (D.common u)

/-- Lemma F.5(iii) (Coordinates at a separation). The matrix Z⁺ has columns indexed by Z ∪ Tₓᵧ. -/
def plus (Z : Side) (η : ℤˣ) :=
  let U := (Z.labels X).image (overQ H.C).col ∪ D.T η
  Matrix.of fun i (u : U) ↦ D.onSide Z u.val i

/-- Lemma F.5(iii,iv) (Coordinates at a separation). Both augmented matrices are TU and
contain the unit vectors. Tₓᵧ lies in Uₓᵧ and represents each host vector there up to sign. -/
def Separator (η : ℤˣ) : Prop :=
  (∀ w ∈ D.T η, w ∈ shared H X) ∧
  (∀ Z, (D.plus Z η).IsTotallyUnimodular ∧ UnitColumns (D.plus Z η)) ∧
  ∀ c, (overQ H.C).col c ∈ shared H X →
    (overQ H.C).col c ∈ D.T η ∨ -(overQ H.C).col c ∈ D.T η

/-- Lemma F.5(ii) (Coordinates at a separation). Record I_Z and its column positions in Q. -/
def privateOutput (Z : Side) : Value :=
  .vec (privateSize H X ν Z) fun i ↦
    .pair (.idx (D.I Z i).val) (.idx (D.pos (.inl ⟨Z, i⟩)).val)

/-- Lemma F.5(iii) (Coordinates at a separation). Give Z⁺ in private and shared coordinates.
List Z in label order, then the columns of Tₓᵧ, repeating any common column. -/
def plusOutput (Z : Side) (η : ℤˣ) : Value :=
  let col := fun u ↦ Value.pair (.rats (D.part Z u)) (.rats (D.common u))
  let labels := Z.labels X
  .pair (.vec labels.card fun i ↦ col ((overQ H.C).col (labels.orderEmbOfFin rfl i)))
    (.ofList col (D.separatorColumns η))

/-- Lemma F.5 (Coordinates at a separation). Output the side spanning the anchors, the indexed
basis, the sign η, Tₓᵧ and both augmented matrices. For ν < 2 either sign bit is valid since Tₓᵧ
does not use η. All coordinates are integral since Q is unimodular and the wⱼ are columns of Q. -/
def encode (η : ℤˣ) : Value :=
  let J := Value.vec ν fun j ↦ .pair (.idx (D.J j).val) (.idx (D.pos (.inr j)).val)
  let basis := Value.pair (.integerMatrix D.Q)
    (.pair (.pair (D.privateOutput .X) (D.privateOutput .Y)) J)
  let sep := Value.pair (.bit (decide (η = 1))) (.ofList .rats (D.separatorColumns η))
  .pair (.bit (decide (SpansAnchors H X))) (.pair basis
    (.pair sep (.pair (D.plusOutput .X η) (D.plusOutput .Y η))))

/-- Proof of Lemma F.5 (Coordinates at a separation). Private coordinates of all columns of Z. -/
def privateMatrix (Z : Side) :=
  Matrix.of fun i (c : Z.labels X) ↦ D.part Z ((overQ H.C).col c.val) i

/-- Proof of Lemma F.5 (Coordinates at a separation), before Claim 1. A private basis B of Z
selects |I_Z| vectors whose matrix B_Z of private coordinates is nonsingular. -/
structure PrivateBasis (Z : Side) where
  B : Fin (privateSize H X ν Z) ↪ ↥(Z.labels X)
  nonsingular : ((D.privateMatrix Z).submatrix id B).det ≠ 0

variable {D} {Z : Side}

/-- Proof of Lemma F.5 (Coordinates at a separation). The square private basis matrix B_Z. -/
def PrivateBasis.matrix (B : D.PrivateBasis Z) := (D.privateMatrix Z).submatrix id B.B

/-- Proof of Lemma F.5 (Coordinates at a separation). Clear c's private coordinates using B
to obtain the residual ρ_B(c) in Uₓᵧ. -/
def PrivateBasis.ρ (B : D.PrivateBasis Z) (c : Z.labels X) : Fin H.d → ℚ :=
  let θ := B.matrix⁻¹ *ᵥ (D.privateMatrix Z).col c
  (overQ H.C).col c.val - ∑ i, θ i • (overQ H.C).col (B.B i).val

/-- Claims 2 and 3 in Lemma F.5 (Coordinates at a separation). The residuals of all columns
of Z as the private basis varies. -/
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

/-- Lemma F.6 (Absorption). The host, private matrices and exports have entries 0 or ±1. -/
def Configuration.Ternary {b : Block} (K : Configuration b) : Prop :=
  (∀ i c, K.H.C i c ∈ Set.range SignType.cast) ∧
    ∀ j, (∀ i f, (K.site j).M i f ∈ Set.range SignType.cast) ∧
      ∀ i f, (K.site j).P i f ∈ Set.range SignType.cast

/-- Lemma F.6 (Absorption). Sum of the configuration dimensions, including the site rows. -/
def Configuration.size {b : Block} (K : Configuration b) : ℕ :=
  b.size + K.newCols + b.m + K.H.d + K.H.h + K.s + ∑ j, (K.site j).r

variable {v : ℕ}

/-- Lemma F.7 (The final host). The incidence vector χₑ has +1 at the tail and −1 at the head. -/
def χ (Γ : ArcEndpoints (Fin v) (Fin h)) (a : Fin h) : Fin v → ℚ :=
  Pi.single (Γ.tail a) 1 - Pi.single (Γ.head a) 1

/-- Lemma F.7 (The final host). The unordered ends of an arc determine its undirected edge. -/
def ends (Γ : ArcEndpoints (Fin v) (Fin h)) (a : Fin h) : Sym2 (Fin v) :=
  s(Γ.tail a, Γ.head a)

/-- Lemma F.7 (The final host). The permutation e sends host labels bijectively to arc labels.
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

/-- Lemma F.7 (The final host). Output the vertex count, ordered arc ends, the bijection,
the matrix of Υ and the images of the terminals. -/
def GraphicRealization.encode (G : GraphicRealization H) : Value :=
  let arcs := Value.vec H.h fun a ↦ .endpoints (G.Γ.tail a, G.Γ.head a)
  .pair (.idx G.v) (.pair arcs (.pair (.vec H.h fun c ↦ .idx (G.e c).val)
    (.pair (.vec G.v fun u ↦ .rats (G.Υ u)) (.vec m fun j ↦ .idx (G.π j).val))))

/-- Equation (F.4) (Cographic rank). The underlying graph of Γ₀ − A keeps all vertices, including
the isolated ones. -/
def deleteArcs (Γ₀ : ArcEndpoints (Fin v) (Fin h)) (A : Finset (Fin h)) :
    SimpleGraph (Fin v) :=
  SimpleGraph.fromRel fun u w ↦ ∃ c ∉ A, Γ₀.tail c = u ∧ Γ₀.head c = w

/-- Equation (F.4) (Cographic rank). The rational kernel vectors supported in A. -/
def supportedKernel (H : Host m) (A : Finset (Fin H.h)) : RationalSpace (Fin H.h) :=
  kernel H.C ⊓ LinearMap.ker (read ℚ (Subtype.val : ↥(Aᶜ) → Fin H.h))

end GraphicHost

open GraphicHost

/-- Lemma F.1 (Properties of TU matrices). With unit columns it suffices to check full minors.
For a full-row-rank TU matrix, each column basis B has determinant ±1 and gives an integral TU
chart. For f outside B, the unique kernel vector supported in B ∪ {f} with entry 1 at f is the
ternary fundamental circuit. Every circuit supported there equals it up to sign. Deleting any
index from a circuit's support leaves a set that extends to a basis. Incidence columns give a
TU matrix. Reduction modulo two preserves nonsingularity and the column matroid and separates
nonzero nonparallel columns. Every triangle has a signed dependence. -/
theorem propertiesOfTUMatrices {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℤ) :
    (UnitColumns M → (∀ J : Fin p → Fin n,
      (M.submatrix id J).det ∈ Set.range SignType.cast) → TU M) ∧
    (TU M → LinearIndependent ℚ (overQ M).row →
      (∀ B, ColumnBasis M B →
        IsUnit (M.submatrix id B).det ∧
        (∃ N : Matrix (Fin p) (Fin n) ℤ,
          overQ N = ((overQ M).submatrix id B)⁻¹ * overQ M ∧ TU N) ∧
        ∀ f ∉ Set.range B, FundamentalCircuit M B f) ∧
      ∀ z, Circuit (kernel M) z → ∀ f ∈ Function.support z,
        ∃ B, ColumnBasis M B ∧ Function.support z ⊆ insert f (Set.range B)) ∧
    ((∀ j, IncidenceColumn (M.col j)) → TU M) ∧
    (TU M →
      let M₂ := M.map (Int.castRingHom (ZMod 2))
      (∀ k (I : Fin k → Fin p) (J : Fin k → Fin n),
        ((overQ M).submatrix I J).det ≠ 0 ↔ (M₂.submatrix I J).det ≠ 0) ∧
      (∀ S, LinearIndepOn ℚ (overQ M).col S ↔ LinearIndepOn (ZMod 2) M₂.col S) ∧
      (∀ a b, M.col a ≠ 0 → M.col b ≠ 0 →
        ¬ Parallel ((overQ M).col a) ((overQ M).col b) → M₂.col a ≠ M₂.col b) ∧
      ∀ a b c, GraphicHost.Triangle M {a, b, c} → ∃ ε δ : ℤˣ,
        M.col c = (ε : ℤ) • M.col a + (δ : ℤ) • M.col b) := by
  sorry

/-- Equation (F.2) (Circuit exports). The field `Site.exports` of Definition F.2(c) requires
each circuit of the private kernel to export zero or a signed member of the assigned set. -/
theorem circuitExports {b : Block} (K : Configuration b) (j : Fin K.s) :
    let F := K.site j
    ∀ z, Circuit (kernel F.M) z →
      F.P *ᵥ z = 0 ∨ ∃ c ∈ F.T, F.P *ᵥ z = K.H.C.col c ∨ F.P *ᵥ z = -K.H.C.col c := by
  sorry

/-- Lemma F.3 (First configuration). Given a system and block index, compute in polynomial bit time
a configuration with no new columns, dimension rank Mᵢ + m − 1 and at most |Eᵢ| + binom(m, 2) host
vectors. Each column forms a site with no private rows. `b.S.m` counts all private rows of the
input system and `b.m` counts the selected block's terminals. -/
theorem firstConfiguration :
    ∃ (q : Program) (d e : ℕ), ∀ b : Block,
      BitRun q d e (b.n + b.S.m + b.S.v + b.S.t) (.pair b.S.input (.idx b.i.val)) fun out ↦
        ∃ K : Configuration b, out = K.encode ∧ K.newCols = 0 ∧
          K.H.d = (overQ b.M).rank + b.m - 1 ∧ K.H.h ≤ b.size + b.m.choose 2 ∧
          ∀ j, (K.site j).r = 0 ∧ (K.site j).F.card = 1 := by
  sorry

/-- Lemma F.4 (Finding separations). For k ≤ 2 with no smaller separation, find
one of order k in polynomial bit time or correctly report that none exists.
The first bit reports success. On success the second field is the mask of X. -/
theorem findingSeparations :
    ∃ (q : Program) (a e : ℕ), ∀ {d h : ℕ} (A : Fin h → IP.Fractions d) (k : ℕ),
      let C := vectors A
      Function.Injective C.col → k ≤ 2 → NoneBelow C k →
      BitRun q a e (d + h) (.pair (.idx k) (.pair (.idx d) (.vec h fun j ↦ .fractions (A j))))
        fun out ↦ (out = GroupConstrainedIP.noResult ∧ ∀ X, ¬ Separation C k X) ∨
          ∃ X, out = GroupConstrainedIP.withResult (.mask X) ∧ Separation C k X := by
  sorry

/-- Equation (F.3) (Common independent sets). Contract the disjoint independent
sets O_X and O_Y separately. For every split of the remaining columns, the two
ranks bound the two parts of any common independent set. -/
theorem commonIndependentBound {d h : ℕ} (C : Matrix (Fin d) (Fin h) ℚ) (k : ℕ)
    (O_X O_Y : Finset (Fin h)) (distinct : Function.Injective C.col)
    (disjoint : Disjoint O_X O_Y) (sizeX : O_X.card = k + 1) (sizeY : O_Y.card = k + 1)
    (indepX : LinearIndepOn ℚ C.col (O_X : Set (Fin h)))
    (indepY : LinearIndepOn ℚ C.col (O_Y : Set (Fin h))) :
    let C₀ := (O_X ∪ O_Y)ᶜ
    let r₁ := contractedRank C O_X
    let r₂ := contractedRank C O_Y
    ∀ I ⊆ C₀, r₁ I = I.card → r₂ I = I.card → ∀ J ⊆ C₀,
      I.card = (I ∩ J).card + (I \ J).card ∧
      (I ∩ J).card + (I \ J).card ≤ r₁ J + r₂ (C₀ \ J) := by
  sorry

/-- Lemma F.5 (Coordinates at a separation). For a minimum separation of order at
most two, exactly one span contains all anchors. If it is Y's span, anchors on X
lie in Uₓᵧ. Compute the integral unimodular basis of (ii) and the set Tₓᵧ of (iii)
in polynomial time, with TU augmented sides containing the unit vectors and all
host vectors in Uₓᵧ represented up to sign as in (iv). -/
theorem coordinatesAtASeparation :
    ∃ (q : Program) (a e : ℕ), ∀ {b : Block} (K : Configuration b) (ν : ℕ)
      (X : Finset (Fin K.H.h)), LeastSeparation K.H ν X →
      (SpansAnchors K.H X ↔ ¬ SpansAnchors K.H Xᶜ) ∧
      (SpansAnchors K.H Xᶜ → ∀ j k hjk, K.H.anchor j k hjk ∈ X →
        (overQ K.H.C).col (K.H.anchor j k hjk) ∈ shared K.H X) ∧
      BitRun q a e (K.H.h + K.H.d + b.m)
        (.pair K.H.input (.pair (.idx ν) (.mask X))) fun out ↦
          ∃ (D : Coordinates K.H X ν) (η : ℤˣ), D.Separator η ∧ out = D.encode η := by
  sorry

/-- Claim 1 in the proof of Lemma F.5 (Private bases and residuals). Assume the
configuration, least separation and basis of (ii) fixed in that proof. Private
bases have determinant ±1, private matrices are TU, mixed residual determinants
are 0 or ±1, and residuals have integral coordinates and span Uₓᵧ at each basis. -/
theorem privateBasesAndResiduals {b : Block} (K : Configuration b) (ν : ℕ)
    (X : Finset (Fin K.H.h)) (least : LeastSeparation K.H ν X) (D : Coordinates K.H X ν) :
    (∀ Z, (∀ B : D.PrivateBasis Z, B.matrix.det = 1 ∨ B.matrix.det = -1) ∧
      (D.privateMatrix Z).IsTotallyUnimodular) ∧
    (∀ (B : D.PrivateBasis .X) (B' : D.PrivateBasis .Y) (a : ℕ), a ≤ ν →
      ∀ (x : Fin ν → ↥X) (y : Fin ν → ↥(Xᶜ)),
        -- Read the first a entries of x and the last ν − a entries of y, allowing repeats.
        let u := fun j ↦ if j.val < a then B.ρ (x j) else B'.ρ (y j)
        (Matrix.of fun i j ↦ D.common (u j) i).det ∈ Set.range SignType.cast) ∧
    (∀ Z (B : D.PrivateBasis Z) c, ∃ z : Fin K.H.d → ℤ,
      (overQ D.Q)⁻¹ *ᵥ B.ρ c = fun i ↦ (z i : ℚ)) ∧
    (∀ Z (B : D.PrivateBasis Z), Submodule.span ℚ (Set.range B.ρ) = shared K.H X) := by
  sorry

/-- Claim 2 in the proof of Lemma F.5 (Three residual directions). Assume the
configuration and basis of (ii) in the case of a least separation of order two.
On either side, varying the private basis gives three nonparallel nonzero residuals. -/
theorem threeResidualDirections {b : Block} (K : Configuration b) (X : Finset (Fin K.H.h))
    (least : LeastSeparation K.H 2 X) (D : Coordinates K.H X 2) :
    ∀ Z, ∃ u : Fin 3 → Fin K.H.d → ℚ, (∀ i, u i ∈ D.residuals Z ∧ u i ≠ 0) ∧
      Pairwise fun i j ↦ ¬ Parallel (u i) (u j) := by
  sorry

/-- Claim 3 in the proof of Lemma F.5 (Common sign). Assume the configuration and
basis of (ii) in the case of a least separation of order two. For one sign η all
residuals on both sides are zero or signed copies of w₁, w₂ or w₁ + η w₂. -/
theorem commonResidualSign {b : Block} (K : Configuration b) (X : Finset (Fin K.H.h))
    (least : LeastSeparation K.H 2 X) (D : Coordinates K.H X 2) :
    ∃ η : ℤˣ, ∀ Z, ∀ u ∈ D.residuals Z, u = 0 ∨ u ∈ D.T η ∨ -u ∈ D.T η := by
  sorry

/-- Lemma F.6 (Absorption). At a least separation of order ν ≤ 2 with all anchors in ⟨Y⟩, the
program returns the encoding of a configuration K′ in polynomial time. Its matrices are ternary.
Its host has dimension d − rank(X) + ν < d and at most |𝒞| + 2 columns, one per direction of
Y ∪ Tₓᵧ. The terminal map is ω in the same Y and XY coordinates. The total number of private rows
increases by rank(X) − ν. If every row-free site of K is a singleton, so is each such site of K′.

Only K′ is encoded. The separator coordinates, sign and two bijections are existential witnesses.
The column bijection fixes the old labels and appends one column per c ∈ X. For any values z on
these fresh columns E′ₓ, the new relation is equivalent to the old private equations together
with the old export equation after adding ∑ c ∈ X, z(c)c to its left side. Setting just E′ₓ to
zero recovers the old relation for arbitrary values on Eᵢ and E′₀. -/
theorem absorption :
    ∃ (q : Program) (a e : ℕ), ∀ {b : Block} (K : Configuration b) (ν : ℕ)
      (X : Finset (Fin K.H.h)), LeastSeparation K.H ν X → SpansAnchors K.H Xᶜ →
      BitRun q a e K.size (.pair K.encode (.pair (.idx ν) (.mask X))) fun out ↦
        ∃ K' : Configuration b, out = K'.encode ∧
          K'.H.d = K.H.d - rankOf (overQ K.H.C) X + ν ∧ K'.H.d < K.H.d ∧
          (∃ (D : Coordinates K.H X ν) (η : ℤˣ), D.Separator η ∧
            RemainingDirections D η K'.H) ∧
          K'.H.h ≤ K.H.h + 2 ∧ K'.newCols = K.newCols + X.card ∧ K'.Ternary ∧
          (∑ j, (K'.site j).r) = (∑ j, (K.site j).r) + privateSize K.H X ν .X ∧
          ((∀ j, (K.site j).r = 0 → (K.site j).F.card = 1) →
            ∀ j, (K'.site j).r = 0 → (K'.site j).F.card = 1) ∧
          -- Keep the old labels. In the original host coordinates, e′_c contributes z c • c.
          (∃ labels : (Fin (b.size + K.newCols) ⊕ ↥X) ≃ Fin (b.size + K'.newCols),
            (∀ i, (labels (.inl i)).val = i.val) ∧
            ∀ (x : Fin (b.size + K.newCols) → ℚ) (z : ↥X → ℚ) (ξ : zeroSum b.m),
              let xF := fun j (f : (K.site j).F) ↦ x f.val
              relation K'.H K'.site (Sum.elim x z ∘ labels.symm) ξ ↔
                (∀ j, xF j ∈ kernel (K.site j).M) ∧
                (∑ j, overQ (K.site j).P *ᵥ xF j) +
                  (∑ c : ↥X, z c • (overQ K.H.C).col c.val) = K.H.ω ξ) ∧
          ∀ (x : Fin (b.size + K.newCols) → ℚ) (ξ : zeroSum b.m),
            let y := fun i : Fin (b.size + K'.newCols) ↦
              if hi : i.val < b.size + K.newCols then x ⟨i.val, hi⟩ else 0
            relation K'.H K'.site y ξ ↔ relation K.H K.site x ξ := by
  sorry

/-- Lemma F.7 (The final host). With no separation of order 0, 1 or 2, compute
in polynomial time a connected simple directed graph, a bijection to its arcs and
the injections Υ and π. Host columns become incidence vectors, traces go to their
specified vertices and triangles become triangles on three distinct vertices. -/
theorem finalHost :
    ∃ (q : Program) (a e : ℕ), ∀ {b : Block} (K : Configuration b),
      NoneBelow (overQ K.H.C) 3 →
      BitRun q a e (K.H.h + K.H.d + b.m) K.H.input fun out ↦
        ∃ G : GraphicRealization K.H, out = G.encode := by
  sorry

/-- Equation (F.4) (Cographic rank). In Step 3 of Lemma F.7 (The final host), let Γ₀ be a connected
loopless digraph whose integral tensions equal the integral kernel of the final host. The rank of
A equals |A| minus the dimension of the rational kernel vectors supported in A.
It also equals |A| + 1 minus the number of components of Γ₀ − A, including isolated vertices. -/
theorem cographicRank {b : Block} (K : Configuration b) (final : NoneBelow (overQ K.H.C) 3)
    {v : ℕ} (Γ₀ : ArcEndpoints (Fin v) (Fin K.H.h))
    (connected : Γ₀.Connected) (loopless : Γ₀.Loopless)
    (tensions : ∀ x, K.H.C *ᵥ x = 0 ↔
      ∃ φ : Fin v → ℤ, ∀ c, x c = φ (Γ₀.head c) - φ (Γ₀.tail c))
    (A : Finset (Fin K.H.h)) :
    let r : ℤ := rankOf (overQ K.H.C) A
    r = (A.card : ℤ) - finrank ℚ (supportedKernel K.H A) ∧
    r = (A.card : ℤ) + 1 - Nat.card (deleteArcs Γ₀ A).ConnectedComponent := by
  sorry

end GroupOptimization.DeltaModularIP
