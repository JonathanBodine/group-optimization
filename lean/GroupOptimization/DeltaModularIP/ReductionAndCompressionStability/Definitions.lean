import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Block.Replace

/-!
# Reduction and compression stability (Appendix B.5–B.7)

All spaces are binary. A partition is given by the fibers of a map p. Empty fibers
carry no elements or private rank. For computations on E the pinned coordinates
of a center are kept as zero columns. Simplification removes them.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## B.5. Columns, blocks and clearing -/

/-- B.5. A block of the partition p, indexed by c. -/
def block (p : E → C) (c : C) := p ⁻¹' {c}

/-- B.5.1. The cut respects the partition if no block meets both sides. -/
def Whole (p : E → C) (Z : Set E) : Prop :=
  ∀ ⦃i j⦄, p i = p j → i ∈ Z → j ∈ Z

/-- B.5. Private basis coordinates J ∩ D. Each prescription there has a unique
extension in V supported on D, i.e. a unique word of S_D. -/
def PrivateBasis (V : BinarySpace E) (D J : Set E) : Prop :=
  ∀ x : E → ZMod 2, ∃! u, u ∈ V ∧ support u ⊆ D ∧ ∀ i ∈ D ∩ J, u i = x i

/-- B.5. The set J collects one private basis for each block. -/
def PrivateBases (V : BinarySpace E) (p : E → C) (J : Set E) : Prop :=
  ∀ c, PrivateBasis V (block p c) J

/-- (C1)–(C2). The disjoint blocks Dᵢ may leave a remainder. J is the union
of their private bases Dᵢ ∩ J, with no pins on the remainder. -/
structure Clearing (V : BinarySpace E) (D : C → Set E) (J : Set E) : Prop where
  disjoint : Pairwise (Disjoint on D)
  covered : J ⊆ ⋃ i, D i
  bases : ∀ i, PrivateBasis V (D i) J

/-- (C2). Restrict a word of V₀ to D, with values in P_D. -/
def clearedRestriction (V : BinarySpace E) (J D : Set E) :
    cleared V J →ₗ[ZMod 2] proj V D :=
  LinearMap.codRestrict (proj V D)
    ((read (ZMod 2) Subtype.val).comp (cleared V J).subtype)
    (fun u ↦ ⟨u.val, u.property.1, rfl⟩)

/-- Lemma B.10. On the cleared space C the directions of D are precisely the
nonzero forms determined by D, by (C2). Each must occur as a coordinate in A.
For A = D the private basis exposes the directions itself. -/
def Representatives (C : BinarySpace E) (D A : Set E) : Prop :=
  ∀ g : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2,
    (∀ x ∈ C, (∀ i ∈ D, x i = 0) → g x = 0) →
    (∃ x ∈ C, g x ≠ 0) → ∃ e ∈ A, ∀ x ∈ C, x e = g x

/-- B.5. Adjoin a list of readings to the projection on D. The forms are
extended linearly to the ambient coordinates, and only evaluated on V. -/
def augment {I : Type} (D : Set E) (g : I → (E → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    (E → ZMod 2) →ₗ[ZMod 2] (D ⊕ I → ZMod 2) where
  toFun x := Sum.elim (read (ZMod 2) Subtype.val x) (fun i ↦ g i x)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' a x := by ext i; cases i <;> simp

/-- B.5. An order-two block is good if adjoining the three directions gives
a regular space. Their common kernel on P_D is S_D and their image is the even plane. -/
def GoodTwo (V : BinarySpace E) (D : Set E) : Prop :=
  ∃ g : Fin 3 → (E → ZMod 2) →ₗ[ZMod 2] ZMod 2,
    (∀ x ∈ V, (∀ i, g i x = 0) ↔ (fun e : D ↦ x e) ∈ sect V D) ∧
    (∀ a b c : ZMod 2, (∃ x ∈ V, g 0 x = a ∧ g 1 x = b ∧ g 2 x = c) ↔ c = a + b) ∧
    Regular (V.map (augment D g))

/-- Lemma B.10. R retains one element per distinct nonzero column of C. -/
structure Simplification (C : BinarySpace E) (R : Set E) : Prop where
  live : ∀ i ∈ R, ∃ x ∈ C, x i ≠ 0
  distinct : ∀ i ∈ R, ∀ j ∈ R, (∀ x ∈ C, x i = x j) → i = j
  cover : ∀ i, (∀ x ∈ C, x i = 0) ∨ ∃ j ∈ R, ∀ x ∈ C, x i = x j

/-- Equation (B.3). Every residual on Z lies in the span of the columns of X.
Equivalently, zero readings on X force zero readings on Z in the center. -/
def Determines (C : BinarySpace E) {R : Set E} (X : Set R) (Z : Set E) : Prop :=
  ∀ x ∈ C, (∀ j ∈ X, x j.val = 0) → ∀ i ∈ Z, x i = 0

/-- Equations (B.3) and (B.4). Assign whole blocks to the two sides X and Xᶜ
of a cut of the simplification, with assigned unions Z and Zᶜ. -/
structure Assignment (V : BinarySpace E) (p : E → C) (J R : Set E)
    (X : Set R) (Z : Set E) : Prop where
  bases : PrivateBases V p J
  simplify : Simplification (cleared V J) R
  whole : Whole p Z
  left : Determines (cleared V J) X Z
  right : Determines (cleared V J) Xᶜ Zᶜ

/-- Equation (B.4). Sum the dimensions of the private sections of the
blocks contained in Z. Empty fibers contribute zero. -/
def privateRank [Fintype C] (V : BinarySpace E) (p : E → C) (Z : Set E) :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ block p c ⊆ Z), finrank (ZMod 2) (sect V (block p c))

/-- Claim B.I. A wing is a small order-two shore with at least three elements
and positive private rank. -/
def Wing (V : BinarySpace E) (small : Set E → Prop) (Z : Set E) : Prop :=
  small Z ∧ 3 ≤ Nat.card Z ∧ conn V Z = 2 ∧ 0 < finrank (ZMod 2) (sect V Z)

/-- Lemma B.11. Order one, with nonregular augmentation by the unique
nonzero form on P_D/S_D. Its kernel characterizes this form over 𝔽₂. -/
def BadOne (V : BinarySpace E) (D : Set E) : Prop :=
  conn V D = 1 ∧ ∃ φ : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2,
    (∀ x ∈ V, φ x = 0 ↔ (fun e : D ↦ x e) ∈ sect V D) ∧
    ¬ Regular (V.map (augment D (fun _ : Unit ↦ φ)))

/-- Lemma B.11. Union of the blocks with indices in 𝒟. Indices outside 𝒟
allow for the remainder X of the ground set. -/
def blocksUnion (p : E → C) (𝒟 : Finset C) : Set E := p ⁻¹' (𝒟 : Set C)

/-- Lemma B.11. The comparison space on E is specified by independent
membership in P_X, the sections on 𝒟₁ and the projections on 𝒟₂. -/
def Detached (V : BinarySpace E) (p : E → C) (𝒟₁ 𝒟₂ : Finset C) (V' : BinarySpace E) :
    Prop :=
  let X := (blocksUnion p (𝒟₁ ∪ 𝒟₂))ᶜ
  ∀ x, x ∈ V' ↔ (fun e : X ↦ x e) ∈ proj V X ∧
    (∀ c ∈ 𝒟₁, (fun e : block p c ↦ x e) ∈ sect V (block p c)) ∧
    (∀ c ∈ 𝒟₂, (fun e : block p c ↦ x e) ∈ proj V (block p c))

/-- Equation (B.5). A selected family has order equal to its size, and q
is the largest such size among subfamilies of 𝒟. -/
def LargestSelection (V : BinarySpace E) (p : E → C) (𝒟 Y : Finset C) : Prop :=
  Y ⊆ 𝒟 ∧ conn V (blocksUnion p Y) = Y.card ∧
  ∀ W ⊆ 𝒟, conn V (blocksUnion p W) = W.card → W.card ≤ Y.card

/-- Equation (B.5). In addition to the selected blocks, 𝒟₂ takes exactly those
unselected blocks whose projection is independent of the projection on Y. -/
def secondFamily (V : BinarySpace E) (p : E → C) (𝒟 Y : Finset C) : Finset C :=
  Y ∪ (𝒟 \ Y).filter fun c ↦
    r V (blocksUnion p (insert c Y)) = r V (blocksUnion p Y) + r V (block p c)

/-! ## B.5.3–B.5.5. Selected sets and triangle cells -/

/-- Lemma B.12 and Claim B.J. A list of pairwise disjoint triples of elements. -/
def DisjointTriples (t : C → Fin 3 → E) : Prop :=
  (∀ i, Injective (t i)) ∧ Pairwise (Disjoint on fun i ↦ Set.range (t i))

/-- Equations (B.6)–(B.7). The cut keeps the selected sets whole. -/
def KeepsWhole (t : C → Fin 3 → E) (X : Set E) : Prop :=
  ∀ i, Set.range (t i) ⊆ X ∨ Set.range (t i) ⊆ Xᶜ

/-- Equations (B.6)–(B.7). The count m(X) of selected sets on a shore. -/
def m (t : C → Fin 3 → E) (X : Set E) := {i | Set.range (t i) ⊆ X}.ncard

/-- Lemma B.12 and equation (B.7). The lower bound is tested only on cuts
that do not split a selected triple. -/
def SelectedCuts (V : BinarySpace E) (t : C → Fin 3 → E) : Prop :=
  ∀ X, KeepsWhole t X → 2 * min (m t X) (m t Xᶜ) ≤ conn V X

/-- Lemma B.12. The left triple is the target. A graphic exterior star or
cographic exterior cycle uses a fresh bit ζ. A graphic exterior cycle or
cographic exterior star copies the target. -/
def Parcel (extraBit : Bool) (x : Fin 3 ⊕ Fin 3 → ZMod 2) : Prop :=
  ∃ a b : ZMod 2, x ∘ Sum.inl = ![a, b, a + b] ∧
    (if extraBit then ∃ ζ : ZMod 2, x ∘ Sum.inr = ![ζ, ζ + a, ζ + b]
     else x ∘ Sum.inr = ![a, b, a + b])

/-- Lemma B.12. Keep nₚ targets and three exterior labels per target.
Q is the set of contractions. All other omitted labels are deleted.
Independent membership of the parcels specifies the entire direct sum. -/
def ParcelMinor (V : BinarySpace E) (t : C → Fin 3 → E) (nₚ : ℕ) : Prop :=
  ∃ (target : Fin nₚ ↪ C) (label : (Fin nₚ × (Fin 3 ⊕ Fin 3)) ↪ E)
    (Q : Set E) (extraBit : Fin nₚ → Bool),
    (∀ i j, label (i, .inl j) = t (target i) j) ∧ Disjoint Q (Set.range label) ∧
    ∀ x, x ∈ (cleared V Q).map (read (ZMod 2) label) ↔
      ∀ i, Parcel (extraBit i) (fun j ↦ x (i, j))

/-- Lemmas B.12–B.13. A threshold n₀ for extracting nₚ parcels works for
every eligible graphic or cographic representation with at least n₀ selected sets. -/
def ParcelThreshold (nₚ n₀ : ℕ) : Prop :=
  ∀ {E T C : Type} [Fintype E] [Fintype T] [Fintype C]
    (H : Graph E T) (V : BinarySpace E) (t : C → Fin 3 → E),
    (V = H.cut ∨ (H.Simple ∧ V = dual H.cut ∧ ∀ i, H.Star (t i))) →
    n₀ ≤ Nat.card C → DisjointTriples t → (∀ i, Triangle V (t i)) →
    SelectedCuts V t → ParcelMinor V t nₚ

/-- Lemma B.13. Count selected blocks in a union X. -/
def blockCount (p : E → C) (M : Finset C) (X : Set E) :=
  (M.filter fun c ↦ block p c ⊆ X).card

/-- Lemma B.13. The partition and the selected bad blocks, including the
hypothesis on cuts respecting the partition. -/
structure Selection (V : BinarySpace E) (p : E → C) (J : Set E) (M : Finset C) : Prop where
  order : ∀ c, conn V (block p c) ≤ 2
  bases : PrivateBases V p J
  directions : ∀ c, conn V (block p c) = 2 →
    Representatives (cleared V J) (block p c) Set.univ
  bad : ∀ c ∈ M, conn V (block p c) = 2 ∧ ¬ GoodTwo V (block p c)
  cuts : ∀ X, Whole p X →
    2 * min (blockCount p M X) (blockCount p M Xᶜ) ≤ conn V X

/-- Claim B.J. A minor on new labels preserving all selected triples in order.
Only unselected elements may be pinned or deleted. -/
def KeepsTriples (V : BinarySpace E) (t : C → Fin 3 → E)
    (W : BinarySpace F) (s : C → Fin 3 → F) : Prop :=
  ∃ (f : F ↪ E) (Q : Set E), Disjoint Q (Set.range f) ∧
    (∀ i j, f (s i j) = t i j) ∧ W = (cleared V Q).map (read (ZMod 2) f)

/-- Lemma B.14. Every sublist of a parent meets the public space in a
subspace spanned by the pairs it contains. -/
def PairGenerated {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype T]
    (x : E → W) (p : E → C) (ι : evenSpace T →ₗ[ZMod 2] W) : Prop :=
  ∀ c, ∀ S ⊆ block p c,
    let L := Submodule.span (ZMod 2) (x '' S) ⊓ LinearMap.range ι
    L = Submodule.span (ZMod 2)
      {y | y ∈ L ∧ ∃ z : evenSpace T, (support z.val).ncard = 2 ∧ ι z = y}

/-- Lemma B.14. Public vectors and the column list generate the domain of Υ. -/
def publicAndColumns {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype T]
    (x : E → W) (ι : evenSpace T →ₗ[ZMod 2] W) :=
  LinearMap.range ι ⊔ Submodule.span (ZMod 2) (Set.range x)

/-- Lemma B.14. Υ is injective on its domain, extends the public identification
by zero outside T, and takes the columns to the columns of the frame F.
The map may be extended linearly off its domain. -/
def CellEmbedding {W Θ I : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype T] [Fintype Θ] (x : E → W) (ι : evenSpace T →ₗ[ZMod 2] W)
    (includeT : T ↪ Θ) (F : GraphicFrame E Θ I) : Prop :=
  ∃ Υ : W →ₗ[ZMod 2] ((Θ → ZMod 2) × (∀ i, Fin (F.dim i) → ZMod 2)),
    Set.InjOn Υ (publicAndColumns x ι : Set W) ∧
    (∀ z, Υ (ι z) = (Function.extend includeT z.val 0, 0)) ∧
    ∀ e, Υ (x e) = F.column e

/-! ## B.6. Estimates, small sides and readings -/

/-- Lemma B.15(4). The old labels inject into the new labels. Restriction is
onto V, and every added coordinate is identically zero or repeats an old one. -/
def ZeroParallelExtension (V : BinarySpace E) (W : BinarySpace F) : Prop :=
  ∃ f : E ↪ F, W.map (read (ZMod 2) f) = V ∧
    ∀ i, (∀ w ∈ W, w i = 0) ∨ ∃ e, ∀ w ∈ W, w i = w (f e)

/-- Claim B.K. For cuts within the order budget the small side is the one
whose projection and section are both regular. -/
def Small (V : BinarySpace E) (X : Set E) : Prop :=
  Regular (proj V X) ∧ Regular (sect V X)

/-- Equation (B.8). Twice the number of members of 𝓕 contained in each
small union of blocks is at most its order. -/
def Minority (V : BinarySpace E) (p : E → C) (b : ℕ) (𝓕 : Finset C) : Prop :=
  ∀ X, Whole p X → conn V X ≤ b → Small V X → 2 * blockCount p 𝓕 X ≤ conn V X

/-- Claim B.L. The elements of V₂ remaining after deleting Y and contracting B. -/
def remaining (Y B : Set E) := (Y ∪ B)ᶜ

/-- Claim B.L. V₂ is obtained by pinning B and dropping Y ∪ B.
In stage two both sets are empty. -/
def secondSpace (V : BinarySpace E) (Y B : Set E) :=
  proj (cleared V B) (remaining Y B)

/-- Claim B.L. Retained parts 𝒜 and untouched blocks 𝒰, on their original labels.
Their union X omits the detached parts and the split-off order-zero parts. -/
structure ReadingData (V : BinarySpace E) (p : E → C) (J Y B : Set E)
    (𝒜 𝒰 : Set (Set E)) (ξ : ℕ) : Prop where
  bases : PrivateBases V p J
  center : dreg (sect V Jᶜ) ≤ ξ
  delete : Whole p Y
  pin : Whole p B
  disjoint : Disjoint Y B
  separate : Disjoint 𝒜 𝒰
  parts : (𝒜 ∪ 𝒰).PairwiseDisjoint id
  inside : ∀ A ∈ 𝒜 ∪ 𝒰, A ⊆ remaining Y B
  retained : ∀ A ∈ 𝒜, Whole p A ∧
    let V₂ := secondSpace V Y B
    let A₂ := (Subtype.val : remaining Y B → E) ⁻¹' A
    conn V₂ A₂ = 1 ∧ Small V₂ A₂ ∧ ¬ BadOne V₂ A₂
  untouched : ∀ D ∈ 𝒰, (∃ c, D = block p c) ∧ Small V D ∧
    ((conn V D = 1 ∧ ¬ BadOne V D) ∨ (conn V D = 2 ∧ GoodTwo V D)) ∧
    Representatives (cleared V J) D Set.univ

/-- Claim B.L. The list ℒ_D consists of all nonzero forms on P_D/S_D,
viewed as elements of the boundary space in (B.2). -/
def Directions (V : BinarySpace E) (D : Set E) :=
  {φ : Dual (ZMod 2) V // φ ∈ bd V D ∧ φ ≠ 0}

/-- Claim B.L. The joint readings are evaluated on all lifts u ∈ V with u|_B = 0.
The left labels are the retained parts, the right labels are pairs (D, φ) for
untouched D and φ ∈ ℒ_D. The forms depend only on the projection onto X. -/
def JointReadings (V : BinarySpace E) (Y B : Set E) (𝒜 𝒰 : Set (Set E))
    (φ : ∀ A : 𝒜, Directions (secondSpace V Y B) (Subtype.val ⁻¹' A.val))
    (ℜ : BinarySpace (𝒜 ⊕ (Σ D : 𝒰, Directions V D.val))) : Prop :=
  ∀ x, x ∈ ℜ ↔ ∃ (u : V) (w : secondSpace V Y B), (∀ e ∈ B, u.val e = 0) ∧
    (∀ e, w.val e = u.val e.val) ∧ (∀ A, x (.inl A) = (φ A).val w) ∧
    ∀ D ψ, x (.inr ⟨D, ψ⟩) = ψ.val u

/-! ## B.6 and B.7. Devices, pins and stars -/

/-- Claim B.M. The two input bits z of a device. -/
abbrev Input := Fin 2 → ZMod 2

/-- Claim B.M. Input parts and marks are linear forms on the input. -/
abbrev InputForm := Dual (ZMod 2) Input

/-- Claim B.M. The private basis P and the normal form
xₑ = αₑ(z) + σₑ(t). At each basis element p the reading is the private bit tₚ. -/
structure NormalForm (D : Device E) where
  P : Set E
  α : E → InputForm
  σ : E → Dual (ZMod 2) (P → ZMod 2)
  inputZero : ∀ p : P, α p = 0
  inverse : ∀ p : P, ∀ t, σ p t = t p
  readings : ∀ z x, (z, x) ∈ D.rel ↔ ∃ t, ∀ e, x e = α e z + σ e t

/-- Claim B.M. Σ_Q collects input sums over subsets whose private sum vanishes. -/
def imposed {D : Device E} (N : NormalForm D) (Q : Set E) : Set InputForm :=
  {j | ∃ Y : Finset E, ↑Y ⊆ Q ∧ ∑ e ∈ Y, N.σ e = 0 ∧ ∑ e ∈ Y, N.α e = j}

/-- Claims B.M and B.N. Physical words available at input z after pinning Q. -/
def fiber (D : Device E) (Q : Set E) (z : Input) :=
  {x | (z, x) ∈ D.rel ∧ ∀ e ∈ Q, x e = 0}

/-- B.7. A star has its indicator in X. The all-ones shift on the star
spans the kernel of the pair-sum map. -/
def starVector (s : Fin 3 → E) : E → ZMod 2 := (Set.range s).indicator 1

/-- Claim B.O. Add the parity of s at the three star coordinates. This replaces
each entry by the sum of the other two. The labels of m₁,m₂,m₃ in the paper
are respectively s₂,s₁,s₃, giving (s₁+s₃, s₂+s₃, s₁+s₂). -/
def pairSum (s : Fin 3 → E) : (E → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) where
  toFun x := x + (x (s 0) + x (s 1) + x (s 2)) • starVector s
  map_add' x y := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply, add_smul]

/-- Claim B.N. The direct minor keeps a distinct physical element for each
mark. At every input its entire fiber consists of the specified readings. -/
def DirectMinor (D : Device E) (Q : Set E) : Prop :=
  ∃ f : D.marks ↪ E, Disjoint Q (Set.range f) ∧
    ∀ z, (fun x ↦ x ∘ f) '' fiber D Q z = {fun j ↦ j.val z}

/-- Claim B.N. A star minor has three marks and exactly the two words
(a(z)+t,b(z)+t,t) at each input, with t free. -/
def StarMinor (D : Device E) (Q : Set E) : Prop :=
  ∃ (a b : InputForm) (s : Fin 3 ↪ E), a ≠ b ∧ D.marks = {a, b, a + b} ∧
    Disjoint Q (Set.range s) ∧ ∀ z, (fun x ↦ x ∘ s) '' fiber D Q z =
      Set.range (fun t : ZMod 2 ↦ ![a z + t, b z + t, t])

/-- Claim B.N. The factor on A uses only the input bit a(z) and the
private bits in A. Complementary factors therefore use disjoint private bits. -/
def Factor {D : Device E} (N : NormalForm D) (a : InputForm) (A : Set E) : Prop :=
  ∀ z z' t t', a z = a z' → (∀ p : N.P, p.val ∈ A → t p = t' p) →
    ∀ e ∈ A, N.α e z + N.σ e t = N.α e z' + N.σ e t'

/-- Claim B.N. In the two-mark case the factors on A and its complement
give a product. A word belongs exactly when each side has a realization
for its own input bit. -/
def ProductOfFactors (D : Device E) (a b : InputForm) (A : Set E) : Prop :=
  ∀ z x, (z, x) ∈ D.rel ↔
    (∃ z' x', (z', x') ∈ D.rel ∧ a z' = a z ∧ Set.EqOn x' x A) ∧
    (∃ z' x', (z', x') ∈ D.rel ∧ b z' = b z ∧ Set.EqOn x' x Aᶜ)

/-- Equation (B.10). A compatible input in Aᵢ realizes the specified mark
values yᵢ and the surviving readings rᵢ in F'ᵢ(yᵢ). This describes membership
in the fiber without choosing an inverse to the mark map. -/
def DeviceFiber (D : Compression E F) (Q K : Set E) (i : Fin D.count)
    (y : F → ZMod 2) (r : K → ZMod 2) : Prop :=
  ∃ z, (∀ j : (D.device i).marks, y (D.coord (.inr ⟨i, j⟩)) = j.val z) ∧
    ∃ x ∈ fiber (D.device i) (Subtype.val ⁻¹' Q) z,
      ∀ (e : deviceSet D i) (h : e.val ∈ K), r ⟨e.val, h⟩ = x e

/-- B.7. Assign A and its marks J together, allowing ties. `MajorityAssignment.devices` splits
two-mark devices first, so each factor has 0, 1 or 3 marks and only unmarked factors can tie. -/
def FollowsMajority (I : Set F) (S : Set E) (L : Set F) (A : Set E) (J : Set F) : Prop :=
  (A ⊆ S ∧ J ⊆ L ∧ (J \ I).ncard ≤ (J ∩ I).ncard) ∨
  (A ⊆ Sᶜ ∧ J ⊆ Lᶜ ∧ (J ∩ I).ncard ≤ (J \ I).ncard)

/-- B.7, majority assignment (a)–(b). For the compressed shore I, S and L
collect the physical elements and marks of the factors assigned to I.
Untouched elements vote for themselves. A two-mark device splits as in
Claim B.N, with a separate vote for each factor. Thus M_I = I ∖ L. -/
structure MajorityAssignment (D : Compression E F) (I : Set F) (S : Set E) (L : Set F) : Prop where
  untouched : ∀ e : {e // D.tag e = none},
    FollowsMajority I S L {e.val} {D.coord (.inl e)}
  devices : ∀ i,
    let d := D.device i
    let label := fun j : d.marks ↦ D.coord (.inr ⟨i, j⟩)
    (d.marks.ncard ≠ 2 ∧ FollowsMajority I S L (deviceSet D i) (Set.range label)) ∨
    ∃ (a b : d.marks) (A : Set (deviceSet D i)), a ≠ b ∧ d.marks = {a.val, b.val} ∧
      ProductOfFactors d a.val b.val A ∧
      FollowsMajority I S L (Subtype.val '' A) {label a} ∧
      FollowsMajority I S L (Subtype.val '' Aᶜ) {label b}

/-! ## Statements -/

open Shared

theorem three_iff [Fintype E] (V : BinarySpace E) :
    ThreeConnected V ↔ Shared.ThreeConnected V := by
  simp only [ThreeConnected, Shared.ThreeConnected, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card (α := E), conn_eq]

theorem rank_univ [Fintype E] (V : BinarySpace E) :
    r V Set.univ = finrank (ZMod 2) V := by
  have h := Binary.finrank_sectionSpace_add_finrank_project V ∅
  have zero : finrank (ZMod 2) (Binary.sectionSpace V ∅) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using (Binary.sectionSpace V ∅).finrank_le)
  rw [zero, zero_add, Set.compl_empty] at h
  exact h

theorem asTangle [Fintype E] {V : BinarySpace E} {ν : ℕ} {small : Set E → Prop}
    (h : Designation V ν small) : Flag.Tangle V ν small := by
  refine ⟨?_, ?_, h.single⟩
  · simpa only [conn_eq] using h.orient
  simpa only [conn_eq] using h.avoid

theorem asSimplification {V : BinarySpace E} {R : Set E}
    (h : Simplification V R) : Block.Simplifies V R :=
  ⟨h.live, h.distinct, h.cover⟩

theorem good_of_augments {V : BinarySpace E} {D : Set E}
    (h : Shared.Wing.Augments V D) : GoodTwo V D := by
  obtain ⟨g, hg, hr⟩ := h
  refine ⟨g, hg.kernel, ?_, hr⟩
  intro a b c
  rw [← hg.triangle.2 a b c]
  constructor
  · rintro ⟨x, hx, ha, hb, hc⟩
    exact ⟨_, ⟨x, hx, rfl⟩, ha, hb, hc⟩
  rintro ⟨_, ⟨x, hx, rfl⟩, ha, hb, hc⟩
  exact ⟨x, hx, ha, hb, hc⟩

theorem privateRank_eq [Fintype E] [Fintype C] {V : BinarySpace E}
    {p : E → C} {J Z : Set E} (hp : Block.Pivots V p J) (hZ : Block.Whole p Z) :
    privateRank V p Z = Nat.card ↥(Z ∩ J) := by
  let I := Finset.univ.filter fun c ↦ block p c ⊆ Z
  have maps : Set.MapsTo p (↑(Z ∩ J).toFinset) (↑I) := by
    intro i hi
    have hz : i ∈ Z := (Set.mem_toFinset.mp hi).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ hZ (Eq.symm hj) hz⟩
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Finset.card_eq_sum_card_fiberwise maps]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have sub := (Finset.mem_filter.mp hc).2
  have eq : ((Z ∩ J).toFinset.filter fun i ↦ p i = c) = (block p c ∩ J).toFinset := by
    ext i
    simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
  rw [eq, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  exact (Block.Private.card (hp c)).symm

end GroupOptimization.DeltaModularIP.Reduction
end
