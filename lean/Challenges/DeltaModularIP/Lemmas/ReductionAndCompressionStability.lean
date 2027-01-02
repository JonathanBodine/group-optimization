import Challenges.DeltaModularIP.Shared.Reduction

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

/-- (C3). The cut respects the partition if no block meets both sides. -/
def Whole (p : E → C) (Z : Set E) : Prop :=
  ∀ ⦃i j⦄, p i = p j → i ∈ Z → j ∈ Z

/-- (C3) and equation (B.4). Sum the dimensions of the private sections of the
blocks contained in Z. Empty fibers contribute zero. -/
def privateRank [Fintype C] (V : BinarySpace E) (p : E → C) (Z : Set E) :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ block p c ⊆ Z), finrank (ZMod 2) (sect V (block p c))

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
  -- Zero extension preserves even weight, and F.even gives even public parts for the columns.
  -- Thus on publicAndColumns the public image lies in evenSpace Θ by linearity.
  -- Fin (F.dim i) indexes a chosen basis of the private space of cell i.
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
Their union X omits the detached parts and the split-off order-zero parts.
A₂ is the same part A on the ground set of V₂. Taking the preimage under
`Subtype.val` lets us evaluate its order and boundary forms there. -/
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
values yᵢ and the surviving readings rᵢ in F'ᵢ(yᵢ). On the device labels Eᵢ,
`Subtype.val ⁻¹' Q` is Qᵢ = Q ∩ Eᵢ. The last line ranges over Kᵢ = K ∩ Eᵢ,
viewing the same label in K for r and in Eᵢ for x. -/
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
Claim B.N, with a separate vote for each factor. Thus M_I = I ∖ L.
The two summands of `D.coord` label untouched elements by `.inl e` and
marks by `.inr ⟨i, j⟩`, keeping equal forms on different devices distinct.
The images under `Subtype.val` put both factors of Eᵢ back in E. -/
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

/-- (B.2) and B.7(2). The cut order is r(X) + r(Xᶜ) − dim V = dim bd(X). Evaluation on a row basis
maps coordinate forms to columns and preserves the dimension of the intersection of their spans. -/
theorem boundarySpace [Fintype E] (V : BinarySpace E) (X : Set E) :
    conn V X = r V X + r V Xᶜ - finrank (ZMod 2) V ∧
    conn V X = finrank (ZMod 2) (bd V X) := by
  sorry

/-- Clearing (C1). The private rows of Dᵢ span the words supported on Dᵢ.
Their sum is direct and complementary in V to V₀. Dropping the pins identifies
V₀ with the center by restriction and gives the center dimension. -/
theorem clearingDecomposition [Fintype E] [Fintype C] (V : BinarySpace E)
    (D : C → Set E) (J : Set E) (h : Clearing V D J) :
    let rows := fun i ↦ cleared V (D i)ᶜ
    let V₀ := cleared V J
    iSupIndep rows ∧ Disjoint (⨆ i, rows i) V₀ ∧ (⨆ i, rows i) ⊔ V₀ = V ∧
    (∃ f : V₀ ≃ₗ[ZMod 2] sect V Jᶜ, ∀ (u : V₀) (e : ↥(Jᶜ)), (f u).val e = u.val e.val) ∧
    finrank (ZMod 2) (sect V Jᶜ) =
      finrank (ZMod 2) V - ∑ i, finrank (ZMod 2) (sect V (D i)) := by
  sorry

/-- Clearing (C2). Restriction modulo the section is onto. The restriction
itself is the unique representative vanishing on the private basis.
The remaining coordinates read linear forms spanning the quotient dual. -/
theorem clearingResiduals [Fintype E] [Fintype C] (V : BinarySpace E)
    (D : C → Set E) (J : Set E) (h : Clearing V D J) (i : C) :
    let B := D i
    let P := proj V B
    let S := (sect V B).submoduleOf P
    let restrict := clearedRestriction V J B
    let π := S.mkQ.comp restrict
    Surjective π ∧
    (∀ (u : cleared V J) (x : P),
      (S.mkQ x = π u ∧ ∀ e : B, e.val ∈ J → x.val e = 0) ↔ x = restrict u) ∧
    ∃ residual : ↥(B \ J) → Dual (ZMod 2) (P ⧸ S),
      (∀ e u, residual e (π u) = u.val e.val) ∧
      Submodule.span (ZMod 2) (Set.range residual) = ⊤ := by
  sorry

/-- Clearing (C3). On a union of blocks clearing removes exactly the private
rank and preserves connectivity. The zero columns on J may be kept on either shore. -/
theorem clearingRanks [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J Z : Set E) (bases : PrivateBases V p J) (whole : Whole p Z) :
    r V Z = privateRank V p Z + r (cleared V J) Z ∧ conn V Z = conn (cleared V J) Z := by
  sorry

/-- Lemma B.10 (Blocks). Partition into small blocks of order at most ν with
private bases. A simplification with more than three elements is three-connected
for ν = 1 and internally four-connected for ν = 2. In the latter case each
nonsingleton has order two and representatives for all three directions,
inside the block itself if it is bad. -/
theorem blocks [Fintype E] (V : BinarySpace E) (ν : ℕ) (small : Set E → Prop)
    (hν : ν = 1 ∨ ν = 2) (hs : Designation V ν small)
    (hc : ν = 2 → ThreeConnected V) :
    ∃ (p : E → E) (J : Set E),
      (∀ c, conn V (block p c) ≤ ν ∧ small (block p c)) ∧ PrivateBases V p J ∧
      (∀ R, Simplification (cleared V J) R → 3 < Nat.card R →
        (ν = 1 → ThreeConnected (proj (cleared V J) R)) ∧
        (ν = 2 → InternallyFourConnected (proj (cleared V J) R))) ∧
      (ν = 2 → ∀ c, let D := block p c
        2 ≤ Nat.card D → conn V D = 2 ∧ Representatives (cleared V J) D Set.univ ∧
          (¬ GoodTwo V D → Representatives (cleared V J) D D)) := by
  sorry

/-- Equation (B.3), lifting a cut in Lemma B.10. The lifted cut has no
larger order. In the equality case both inclusions of spans from the
assignment are equalities, expressed by equality of the respective ranks.
Zero pins in the padded center contribute nothing to r_C(Z) or r_C(Zᶜ). -/
theorem liftCut [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J R : Set E) (X : Set R) (Z : Set E) (h : Assignment V p J R X Z) :
    let C₀ := cleared V J
    let K := proj C₀ R
    conn V Z = r C₀ Z + r C₀ Zᶜ - finrank (ZMod 2) C₀ ∧
    r C₀ Z + r C₀ Zᶜ - finrank (ZMod 2) C₀ ≤ r K X + r K Xᶜ - r K Set.univ ∧
    r K X + r K Xᶜ - r K Set.univ = conn K X ∧
    (conn V Z = conn K X → r C₀ Z = r K X ∧ r C₀ Zᶜ = r K Xᶜ) := by
  sorry

/-- Equation (B.4), private rank gain in Lemma B.10. The sum of private
ranks on Z is |Z ∩ J|, one coordinate for each basis vector. The gain is
at least the rank lost on passing from K to the opposite shore. -/
theorem privateRankGain [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J R : Set E) (X : Set R) (Z : Set E) (h : Assignment V p J R X Z) :
    let K := proj (cleared V J) R
    finrank (ZMod 2) (sect V Z) = finrank (ZMod 2) V - r V Zᶜ ∧
    privateRank V p Z + r K Set.univ - r K Xᶜ ≤ finrank (ZMod 2) (sect V Z) := by
  sorry

/-- Claim B.I (Wing exposure). In the order-two case of Lemma B.10, V is
three-connected and small designates the small shores. A wing with at least
four elements admits a private basis exposing all three directions. -/
theorem wingExposure [Fintype E] (V : BinarySpace E) (small : Set E → Prop)
    (_hs : Designation V 2 small) (hc : ThreeConnected V)
    (Z : Set E) (hZ : Wing V small Z) (hsize : 4 ≤ Nat.card Z) :
    ∃ J ⊆ Z, PrivateBasis V Z J ∧ Representatives (cleared V J) Z Z := by
  sorry

/-- Lemma B.11 (Detaching order-one blocks). For layer number at most k,
split the disjoint bad blocks into two families. The direct sum of their
sections and projections with the projection on the remainder is at distance
at most 2(2^(2k+6) − 1) from V. -/
theorem detachingOrderOneBlocks (k : ℕ) [Fintype E] [Fintype C] (V : BinarySpace E)
    (p : E → C) (𝒟 : Finset C) (hk : layers V ≤ k) (bad : ∀ c ∈ 𝒟, BadOne V (block p c)) :
    ∃ (𝒟₁ 𝒟₂ : Finset C) (V' : BinarySpace E), Disjoint 𝒟₁ 𝒟₂ ∧ 𝒟₁ ∪ 𝒟₂ = 𝒟 ∧
      Detached V p 𝒟₁ 𝒟₂ V' ∧ dist V V' ≤ 2 * (2 ^ (2 * k + 6) - 1) := by
  sorry

/-- Equation (B.5), the second family in Lemma B.11. With Y the selected
subfamily of largest size q, the projection ranks of the blocks of 𝒟₂
sum to at most the rank of their joint section plus q. -/
theorem secondFamilyRank [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (𝒟 Y : Finset C) (h : ∀ c ∈ 𝒟, BadOne V (block p c))
    (hY : LargestSelection V p 𝒟 Y) :
    let 𝒟₂ := secondFamily V p 𝒟 Y
    ∑ c ∈ 𝒟₂, r V (block p c) ≤
      finrank (ZMod 2) (sect V (blocksUnion p 𝒟₂)) + Y.card := by
  sorry

/-- Lemma B.12 (Six-element parcels). Sufficiently many disjoint triangles satisfying the cut
condition give a minor of nₚ independent parcels. The space is graphic or cographic. The latter
requires a simple graph and `Graph.Star` for each triple, so it lists all edges at a vertex.
`DisjointTriples` gives three distinct edges, hence degree three. Each target reads (a,b,a+b) on
independent bits. Its exterior reads either (a,b,a+b) or (ζ,ζ+a,ζ+b) for a fresh bit ζ. -/
theorem sixElementParcels (nₚ : ℕ) (hn : 1 ≤ nₚ) :
    ∃ n₀ : ℕ, ParcelThreshold nₚ n₀ := by
  sorry

/-- Equation (B.6), vertex boundary in Lemma B.12. Assume `SelectedCuts H.cut t`.
If a cut keeps the stars whole and 0 < m(X) ≤ m(Xᶜ), then X has at least 2m(X)+1
boundary vertices. In the graphic case, Lemma B.12 first shows that replacing
triangles with stars preserves the orders of cuts keeping the selected sets whole. -/
theorem starBoundary [Fintype E] [Fintype T] [Fintype C] (H : Graph E T)
    (t : C → Fin 3 → E) (_dis : DisjointTriples t) (_stars : ∀ i, H.Star (t i))
    (cuts : SelectedCuts H.cut t) (X : Set E) (whole : KeepsWhole t X)
    (positive : 0 < m t X) (minority : m t X ≤ m t Xᶜ) :
    2 * m t X + 1 ≤ (H.boundary X).ncard := by
  sorry

/-- Equation (B.6) from the original triangles of Lemma B.12. In the graphic case
each selected cycle becomes a star at a fresh center, with the same three vertices
as neighbors. All other edges keep their endpoints. In the simple cographic case
the stars are already present. In both cases the graphic cut order agrees with the
original order on every whole-triple cut, giving the bound of `starBoundary`. -/
theorem starBoundaryTransfer [Fintype E] [Fintype T] [Fintype C] (H : Graph E T)
    (t : C → Fin 3 → E) (dis : DisjointTriples t) :
    let transfer (V : BinarySpace E) {U : Type} (G : Graph E U) :=
      (∀ X, KeepsWhole t X → conn G.cut X = conn V X) ∧
      ∀ X, KeepsWhole t X → 0 < m t X → m t X ≤ m t Xᶜ →
        2 * m t X + 1 ≤ (G.boundary X).ncard
    ((∀ i, Triangle H.cut (t i)) → SelectedCuts H.cut t →
      ∃ G : Graph E (T ⊕ C),
        (∀ e, (∀ i, e ∉ Set.range (t i)) → G.joins e (.inl (H.tail e)) (.inl (H.head e))) ∧
        (∀ i, ∃ v : Fin 3 ↪ T,
          (∀ j k, j ≠ k → ∃ e ∈ Set.range (t i), H.joins e (v j) (v k)) ∧
          ∀ j, G.joins (t i j) (.inr i) (.inl (v j))) ∧
        (∀ i, G.Star (t i)) ∧ transfer H.cut G) ∧
    (H.Simple → (∀ i, H.Star (t i)) → (∀ i, Triangle (dual H.cut) (t i)) →
      SelectedCuts (dual H.cut) t → transfer (dual H.cut) H) := by
  sorry

/-- Lemma B.13 (Selected bad blocks). Suppose κ(V) ≤ k and the blocks have order at most
two and private bases. Every internally four-connected minor of the center has distance
at most a to regularity, and the center represents every direction of each order-two block.
Select bad order-two blocks so that every cut respecting the partition has order at least
twice the smaller number selected on either side. A uniform B.12 threshold n₀ for k + 8a + 1
parcels suffices for all such choices. For every ℓ ≥ max(6,n₀), the number selected is
strictly less than 2(8a+1)(ℓ+8a). -/
theorem selectedBadBlocksUniform (k a : ℕ) :
    ∃ n₀ : ℕ, ParcelThreshold (k + 8 * a + 1) n₀ ∧
      ∀ ℓ : ℕ, max 6 n₀ ≤ ℓ →
        ∀ {E C : Type} [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
          (J : Set E) (M : Finset C), layers V ≤ k → InternalBound (sect V Jᶜ) a →
          Selection V p J M → M.card < 2 * (8 * a + 1) * (ℓ + 8 * a) := by
  sorry

/-- Lemma B.13, estimate for any B.12 threshold. If κ(V) ≤ k and a bounds the
distance of every internally four-connected minor of the center to regularity,
then the whole-block cut and direction hypotheses give |M| < 2(8a+1)(ℓ+8a)
for each ℓ ≥ max(6,n₀). -/
theorem selectedBadBlocks (k a n₀ ℓ : ℕ) (threshold : ParcelThreshold (k + 8 * a + 1) n₀)
    (large : max 6 n₀ ≤ ℓ) [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J : Set E) (M : Finset C) (hk : layers V ≤ k) (center : InternalBound (sect V Jᶜ) a)
    (sel : Selection V p J M) : M.card < 2 * (8 * a + 1) * (ℓ + 8 * a) := by
  sorry

/-- Equation (B.7) in Lemma B.13. The simplified center K contains disjoint
triangles satisfying the cut condition of Claim B.J. For each selected block
the underlying columns in the cleared space are exactly its three directions. -/
theorem selectedTriangles [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J R : Set E) (M : Finset C) (sel : Selection V p J M)
    (simpR : Simplification (cleared V J) R) (many : 6 ≤ M.card) :
    let U := cleared V J
    let K := proj U R
    ∃ t : ↥M → Fin 3 → R, DisjointTriples t ∧ (∀ i, Triangle K (t i)) ∧
      (∀ i, Set.range (fun j ↦ column U (t i j).val) =
        {φ | φ ∈ columnSpan U (block p i.val) ∧ φ ≠ 0}) ∧
      SelectedCuts K t := by
  sorry

/-- Equation (B.7), lifting a cut for any disjoint list of triples representing
the selected directions. Every cut keeping them whole has order at least
twice the smaller number of selected sets on a side. -/
theorem selectedCut [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J R : Set E) (M : Finset C) (sel : Selection V p J M)
    (simpR : Simplification (cleared V J) R) (t : ↥M → Fin 3 → R)
    (many : 6 ≤ M.card) (dis : DisjointTriples t)
    (directions : ∀ i, Set.range (fun j ↦ column (cleared V J) (t i j).val) =
      {φ | φ ∈ columnSpan (cleared V J) (block p i.val) ∧ φ ≠ 0})
    (X : Set R) (whole : KeepsWhole t X) :
    2 * min (m t X) (m t Xᶜ) ≤ conn (proj (cleared V J) R) X := by
  sorry

/-- Claim B.J (Reduction to a smallest minor). In the reduction in Lemma B.13
there are at least six disjoint selected triples with zero column sums, and
(B.7) holds. A smallest minor retaining the triples and (B.7) is internally
four-connected and simple, and the triples are triangles with pairwise
independent spans. -/
theorem smallestMinor [Fintype E] [Fintype C] [Fintype F] (V : BinarySpace E)
    (t : C → Fin 3 → E) (many : 6 ≤ Nat.card C) (dis : DisjointTriples t)
    (sums : ∀ i, ∑ j, column V (t i j) = 0) (cuts : SelectedCuts V t)
    (W : BinarySpace F) (s : C → Fin 3 → F) (minor : KeepsTriples V t W s)
    (kept : SelectedCuts W s)
    (least : ∀ {G : Type} [Fintype G] (U : BinarySpace G) (u : C → Fin 3 → G),
      KeepsTriples V t U u → SelectedCuts U u → Nat.card F ≤ Nat.card G) :
    InternallyFourConnected W ∧ (∀ e, column W e ≠ 0) ∧ Injective (column W) ∧
    (∀ i, Triangle W (s i)) ∧ Pairwise (Disjoint on fun i ↦ columnSpan W (Set.range (s i))) := by
  sorry

/-- Lemma B.14 (Triangle cells). Here E indexes the columns (I in the paper), C indexes
the parents, and I indexes the refining cells (𝒞 in the paper). If the parent spans are
independent modulo the public space and all their sublists have pair-generated public
traces, a frame with small cells embeds the columns and extends the public identification. -/
theorem triangleCells {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype E] [Fintype C] [Fintype T] (x : E → W) (p : E → C)
    (ι : evenSpace T →ₗ[ZMod 2] W) (inj : Injective ι) (large : 4 ≤ Nat.card T)
    (independent : iSupIndep fun c ↦
      (Submodule.span (ZMod 2) (x '' block p c)).map (LinearMap.range ι).mkQ)
    (pairs : PairGenerated x p ι) :
    ∃ (Θ I : Type) (_ : Fintype Θ) (_ : Fintype I) (includeT : T ↪ Θ)
      (F : GraphicFrame E Θ I), (∀ e f, F.cell e = F.cell f → p e = p f) ∧
      CellEmbedding x ι includeT F ∧ F.SmallCells := by
  sorry

/-- Lemma B.15 (Elementary estimates). In `MinorOn V F M'`, choose D with F ⊆ D.
Take the section on D by pinning Dᶜ to zero, then delete D ∖ F to obtain M' on F.
Any lift of a minor cut bounds its order from above. An edit changes the order by at most
twice its distance. Both sandwich inclusions have codimension the cut order and give
distance bounds. Distance to regularity is subadditive over direct sums and unchanged
by zero and parallel extensions. All spaces on at most six elements are regular. -/
theorem elementaryEstimates [Fintype E] (V V' : BinarySpace E) (X : Set E) :
    (∀ (F : Set E) (M' : BinarySpace F), MinorOn V F M' →
      ∀ (Y : Set F) (Y' : Set E), Y' ⊆ Fᶜ → conn M' Y ≤ conn V (Subtype.val '' Y ∪ Y')) ∧
    |(conn V X : ℤ) - conn V' X| ≤ 2 * (dist V V' : ℤ) ∧
    (let S := cutSum X (sect V X) (sect V Xᶜ)
     let P := cutSum X (proj V X) (proj V Xᶜ)
     S ≤ V ∧ V ≤ P ∧ finrank (ZMod 2) V - finrank (ZMod 2) S = conn V X ∧
     finrank (ZMod 2) P - finrank (ZMod 2) V = conn V X ∧
     dreg V ≤ conn V X + dreg (sect V X) + dreg (sect V Xᶜ) ∧
     dreg V ≤ conn V X + dreg (proj V X) + dreg (proj V Xᶜ)) ∧
    (∀ {F : Type} [Fintype F] (W : BinarySpace F), dreg (directSum V W) ≤ dreg V + dreg W) ∧
    (∀ {F : Type} [Fintype F] (W : BinarySpace F), ZeroParallelExtension V W → dreg W = dreg V) ∧
    (Nat.card E ≤ 6 → Regular V) := by
  sorry

/-- Claim B.K (Small sides). For each shore of order at most b, assume α bounds the
distance to regularity of its projection and section whenever the respective layer number
is below k. In Theorem 6.10(1) this follows by induction since both are minors of V in 𝒦ₐ.
Above the stated threshold, exactly one shore of each such cut has regular projection and
section. These small shores include ∅ and singletons, no three cover E, and subsets and
binary unions are small whenever their order is at most b. -/
theorem smallSides [Fintype E] (V : BinarySpace E) (k a α b : ℕ) (_hk : 1 ≤ k)
    (_class : InternalBound V a) (count : layers V = k)
    (shoreBound : ∀ X : Set E, conn V X ≤ b →
      (layers (proj V X) < k → dreg (proj V X) ≤ α) ∧
      (layers (sect V X) < k → dreg (sect V X) ≤ α))
    (_hb : 1 ≤ b) (far : max (2 * α + b) (3 * b) < dreg V) :
    Designation V b (Small V) ∧ Small V ∅ ∧
    (∀ X Y, conn V X ≤ b → Small V X → Y ⊆ X → conn V Y ≤ b → Small V Y) ∧
    (∀ X Y, conn V X ≤ b → conn V Y ≤ b → Small V X → Small V Y →
      conn V (X ∪ Y) ≤ b → Small V (X ∪ Y)) := by
  sorry

/-- Equation (B.8), a maximal family in stage one of Theorem 6.10(1).
Among the bad blocks choose an inclusion-maximal family satisfying the
minority inequality on every small union. -/
theorem minorityFamily [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (b : ℕ) (bad : Finset C) (_blocks : ∀ c, conn V (block p c) ≤ 2 ∧ Small V (block p c))
    (_bad : ∀ c, c ∈ bad ↔ conn V (block p c) = 2 ∧ ¬ GoodTwo V (block p c)) :
    ∃ 𝓕 ⊆ bad, Minority V p b 𝓕 ∧
      ∀ 𝓖 ⊆ bad, 𝓕 ⊆ 𝓖 → Minority V p b 𝓖 → 𝓖 = 𝓕 := by
  sorry

/-- Stage one, Step 1 after (B.8). The same m from Lemma B.13 bounds every family
of bad order-two blocks satisfying (B.8), including the one chosen by `minorityFamily`.
For any m + 1 members, `Designation.orient` from Claim B.K supplies a small shore
on each whole-block cut of order at most b. Higher orders already exceed 2(m + 1). -/
theorem minorityFamilyBound (k a : ℕ) :
    ∃ m : ℕ, ∀ {E C : Type} [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
      (J : Set E), layers V ≤ k → InternalBound (sect V Jᶜ) a →
      (∀ M, Selection V p J M → M.card ≤ m) ∧
      (let b := 4 * m + 2
       (∀ X, Whole p X → conn V X ≤ b → Small V X ∨ Small V Xᶜ) →
       (∀ c, conn V (block p c) ≤ 2) → PrivateBases V p J →
       (∀ c, conn V (block p c) = 2 → Representatives (cleared V J) (block p c) Set.univ) →
       ∀ 𝓕 : Finset C, (∀ c ∈ 𝓕, conn V (block p c) = 2 ∧ ¬ GoodTwo V (block p c)) →
         Minority V p b 𝓕 → 𝓕.card ≤ m) := by
  sorry

/-- Claim B.L (Joint readings). In both stages of Theorem 6.10(1) take the
private bases, the center bound ξ, the deletions and contractions, the retained
order-one parts and untouched blocks as in ReadingData. Reading the single
direction of each retained part and all directions of each untouched block
on the projection onto X gives a space at distance at most ξ from regularity. -/
theorem jointReadings [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J Y B : Set E) (𝒜 𝒰 : Set (Set E)) (ξ : ℕ) (data : ReadingData V p J Y B 𝒜 𝒰 ξ)
    (φ : ∀ A : 𝒜, Directions (secondSpace V Y B) (Subtype.val ⁻¹' A.val))
    (ℜ : BinarySpace (𝒜 ⊕ (Σ D : 𝒰, Directions V D.val)))
    (readings : JointReadings V Y B 𝒜 𝒰 φ ℜ) : dreg ℜ ≤ ξ := by
  sorry

/-- Normalization for Claims B.M and B.N. Every device has a coordinate
basis P of its private space and a linear input lift vanishing on P. -/
theorem deviceNormalForm [Fintype E] (D : Device E) : Nonempty (NormalForm D) := by
  sorry

/-- Claim B.M (Pins impose marks). After pinning Q, an input z is attainable
exactly when every form in Σ_Q vanishes on z. For the mark set J, Σ_Q ∩ J spans Σ_Q.
Every nonzero input part is a mark, and every mark is a sum of input parts.
Inputs agreeing on all marks have identical physical fibers for every pin set. -/
theorem pinsImposeMarks [Fintype E] (D : Device E) (N : NormalForm D) :
    (∀ Q, (∀ z, (fiber D Q z).Nonempty ↔ ∀ j ∈ imposed N Q, j z = 0) ∧
      imposed N Q = (Submodule.span (ZMod 2) (imposed N Q ∩ D.marks) : Set InputForm)) ∧
    (∀ e, N.α e ≠ 0 → N.α e ∈ D.marks) ∧
    (∀ j ∈ D.marks, ∃ Y : Finset E, ∑ e ∈ Y, N.α e = j) ∧
    ∀ z z', (∀ j ∈ D.marks, j z = j z') → ∀ Q, fiber D Q z = fiber D Q z' := by
  sorry

/-- B.7, estimate (1). At distance at most t on common labels, every projection
rank changes by at most t, and cut orders and branch-width by at most 2t. -/
theorem compressionEditBounds [Fintype E] (X Y : BinarySpace E) (t : ℕ) (h : dist X Y ≤ t) :
    (∀ A, |(r X A : ℤ) - r Y A| ≤ t) ∧
    (∀ A, |(conn X A : ℤ) - conn Y A| ≤ 2 * (t : ℤ)) ∧
    |(branchWidth X : ℤ) - branchWidth Y| ≤ 2 * (t : ℤ) := by
  sorry

-- B.7, estimate (2) is the second equality in `boundarySpace` (B.2).
/-- B.7, estimate (3). Rank and corank bound distance to regularity, cut orders and branch-width. -/
theorem rankCorankBounds [Fintype E] (X : BinarySpace E) :
    let b := min (finrank (ZMod 2) X) (Nat.card E - finrank (ZMod 2) X)
    dreg X ≤ b ∧ (∀ A, conn X A ≤ b) ∧ branchWidth X ≤ b := by
  sorry

/-- Claim B.N (Extraction). For every device take any normal form as in
`deviceNormalForm`. Pins of private bits and elements with zero input part leave
every input attainable and give a direct or star minor after deletions. With
two marks the device factors across a partition with disjoint private bits. -/
theorem extraction [Fintype E] (D : Device E) (N : NormalForm D) :
    (∃ Q : Set E, (∀ e ∈ Q, e ∈ N.P ∨ N.α e = 0) ∧ (∀ z, (fiber D Q z).Nonempty) ∧
      (DirectMinor D Q ∨ StarMinor D Q)) ∧
    ∀ a b : InputForm, a ≠ b → D.marks = {a, b} →
      ∃ A : Set E, Factor N a A ∧ Factor N b Aᶜ ∧ ProductOfFactors D a b A := by
  sorry

/-- Claim B.O (Star conversion keeps nonregular layers). In the proof of
Theorem 6.11(1), the three distinct coordinates form a star of X. Replacing
them by their pair sums cannot increase the layer number. -/
theorem starConversionLayers [Fintype E] (X : BinarySpace E) (s : Fin 3 → E)
    (distinct : Injective s) (star : starVector s ∈ X) :
    layers (X.map (pairSum s)) ≤ layers X := by
  sorry

/-- Equation (B.9), device cut. For a compression in Theorem 6.11(1),
the codimension of the sum of the two sections at a device equals its
cut order and is at most two. -/
theorem deviceCut [Fintype E] [Fintype F] (V : BinarySpace E) (Vbar : BinarySpace F)
    (D : Compression E F) (compression : D.Realizes V Vbar) (i : Fin D.count) :
    let A := deviceSet D i
    conn V A = finrank (ZMod 2) V - finrank (ZMod 2) (sect V A) -
      finrank (ZMod 2) (sect V Aᶜ) ∧ conn V A ≤ 2 := by
  sorry

/-- Equation (B.10), fibers of the minor in Theorem 6.11(1). In the case
with at most three survivors per device, a surviving word is exactly the
restriction on K₀ and a choice from each surviving fiber F'ᵢ(yᵢ) for a
compressed word vanishing on Q₀ with yᵢ ∈ mᵢ(Aᵢ). The labels tagged `none`
form E₀. The two tests on `.inl e` range over Q₀ = Q ∩ E₀ and K₀ = K ∩ E₀,
respectively. `DeviceFiber` handles the marks in the other summand. -/
theorem minorFibers [Fintype E] [Fintype F] (V : BinarySpace E) (Vbar : BinarySpace F)
    (D : Compression E F) (compression : D.Realizes V Vbar) (Q K : Set E)
    (apart : Disjoint Q K) (connected : InternallyFourConnected (proj (cleared V Q) K))
    (large : 7 ≤ K.ncard) (few : ∀ i, (K ∩ deviceSet D i).ncard ≤ 3) :
    ∀ r, r ∈ proj (cleared V Q) K ↔ ∃ y ∈ Vbar,
      (∀ e : {e // D.tag e = none}, e.val ∈ Q → y (D.coord (.inl e)) = 0) ∧
      (∀ (e : {e // D.tag e = none}) (h : e.val ∈ K), r ⟨e.val, h⟩ = y (D.coord (.inl e))) ∧
      ∀ i, DeviceFiber D Q K i y r := by
  sorry

/-- Lemma B.16 (Amalgams are dual frames). Across the partition A, Aᶜ,
a graphic amalgam has a dual represented by a graphic frame with small cells
refining that partition. Every cell has order at most two in V. -/
theorem amalgamsAreDualFrames [Fintype E] (V : BinarySpace E) (A : Set E)
    (amalgam : GraphicAmalgam V A) :
    ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (F : GraphicFrame E Θ C),
      F.Represents (dual V) ∧ F.SmallCells ∧
      (∀ c, block F.cell c ⊆ A ∨ block F.cell c ⊆ Aᶜ) ∧
      ∀ c, conn V (block F.cell c) ≤ 2 := by
  sorry

/-- B.7, majority assignment (a). Every compressed cut admits an assignment.
For every such assignment the physical cut has at most the compressed order. -/
theorem majorityCut [Fintype E] [Fintype F] (V : BinarySpace E) (Vbar : BinarySpace F)
    (D : Compression E F) (compression : D.Realizes V Vbar) (I : Set F) :
    (∃ S L, MajorityAssignment D I S L) ∧
    ∀ S L, MajorityAssignment D I S L → conn V S ≤ conn Vbar I := by
  sorry

/-- B.7, majority assignment (b). The marks in I belonging to factors
assigned to the opposite shore have projection rank at most the cut order. -/
theorem majorityMisplaced [Fintype E] [Fintype F] (V : BinarySpace E) (Vbar : BinarySpace F)
    (D : Compression E F) (compression : D.Realizes V Vbar) (I : Set F) (S : Set E)
    (L : Set F) (assignment : MajorityAssignment D I S L) :
    r Vbar (I \ L) ≤ conn Vbar I := by
  sorry

end GroupOptimization.DeltaModularIP.Reduction
