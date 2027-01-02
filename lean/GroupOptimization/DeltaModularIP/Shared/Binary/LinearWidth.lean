import GroupOptimization.DeltaModularIP.Shared.Replication.Foundations

/-! # Disjoint coordinates and parallel extension

The two sides of a cut
can also be assembled on the original labels.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {K ι κ : Type} [Field K]

/-- Independent choices of words on two disjoint sets of labels. -/
def directSum (U : Submodule K (ι → K)) (V : Submodule K (κ → K)) :
    Submodule K (ι ⊕ κ → K) :=
  U.comap (Replication.read K Sum.inl) ⊓ V.comap (Replication.read K Sum.inr)

/-- Reassemble two independent words on complementary shores. -/
def cutSum (S : Set ι) (U : Submodule K (S → K)) (V : Submodule K (↥(Sᶜ) → K)) :
    Submodule K (ι → K) :=
  U.comap (restrictCoords K S) ⊓ V.comap (restrictCoords K Sᶜ)

/-- The new coordinate copies the old coordinate at `i`. -/
def parallelExtension (U : Submodule K (ι → K)) (i : ι) :
    Submodule K (ι ⊕ Unit → K) :=
  Replication.copies U (Sum.elim id (fun _ ↦ i))

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Gluing on one edge or on a triangle

The markers are ordered, and the two inputs have disjoint label types.
Gluing imposes coordinate agreement before forgetting both sets of markers.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {ι κ μ : Type}
variable (U : Submodule (ZMod 2) (ι → ZMod 2)) (V : Submodule (ZMod 2) (κ → ZMod 2))

/-- Pairs of words agreeing on every marker. -/
def matching (a : μ → ι) (b : μ → κ) : Submodule (ZMod 2) (ι ⊕ κ → ZMod 2) :=
  directSum U V ⊓ LinearMap.ker
    (Replication.read (ZMod 2) (Sum.inl ∘ a) - Replication.read (ZMod 2) (Sum.inr ∘ b))

/-- Remove the markers from an agreeing pair. -/
def glue (a : μ → ι) (b : μ → κ) :
    Submodule (ZMod 2) ((↥(Set.range a)ᶜ ⊕ ↥(Set.range b)ᶜ) → ZMod 2) :=
  Replication.copies (matching U V a b) (Sum.map Subtype.val Subtype.val)

/-- On a non-loop the one-coordinate projection is the full binary field. -/
def Nonloop (i : ι) : Prop := ∀ x, ∃ u ∈ U, u i = x

/-- The projection on the ordered triple is exactly the binary even plane. -/
def Triangle (a : Fin 3 → ι) : Prop :=
  Function.Injective a ∧ ∀ x y z : ZMod 2,
    (∃ u ∈ U, u (a 0) = x ∧ u (a 1) = y ∧ u (a 2) = z) ↔ z = x + y

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Compatible signs at an edge and at a triangle

A triangle yields an all-ones binary kernel vector on its three columns.
Paper II lifts this vector to a signed dependence. Consequently the sum of
the first two signed activities is, up to sign, the third activity.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Matrix Polyhedra Verifier

variable {ι : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}

theorem Triangle.relation {U : Submodule (ZMod 2) (ι → ZMod 2)} {a : Fin 3 → ι}
    (h : Triangle U a) {x} (hx : x ∈ U) : x (a 2) = x (a 0) + x (a 1) :=
  (h.2 _ _ _).mp ⟨x,hx,rfl,rfl,rfl⟩

namespace Glue

/-- Repeating the same marker with opposite signs encodes a single check. -/
theorem edge_compatible (A : Matrix (Fin r) ι ℤ) (i : ι) :
    Compatible A (fun _ ↦ i) ![1,-1] := by
  constructor
  · intro k
    fin_cases k <;> decide
  · intro u _
    simp [Ternary]

private theorem signed_dependence (hA : A.IsTotallyUnimodular) {a : Fin 3 → ι}
    (ha : ∀ x ∈ rowSpace A, x (a 2) = x (a 0) + x (a 1)) :
    ∃ t : Fin 3 → ℤ, (∀ k, t k = 1 ∨ t k = -1) ∧
      ∀ i, A i (a 0) * t 0 + A i (a 1) * t 1 + A i (a 2) * t 2 = 0 := by
  have hz : ((A.submatrix id a).map (Int.castRingHom (ZMod 2))) *ᵥ
      (fun _ ↦ ((1 : ℤ) : ZMod 2)) = 0 := by
    funext i
    have hi := ha ((A.map (Int.castRingHom (ZMod 2))).row i) (Submodule.subset_span ⟨i,rfl⟩)
    change (A i (a 2) : ZMod 2) = A i (a 0) + (A i (a 1) : ZMod 2) at hi
    simp only [mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply,submatrix_apply,
      id_eq,Int.coe_castRingHom,Int.cast_one,mul_one,Pi.zero_apply]
    rw [← hi]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨t,ht,he⟩ := binary_signing (hA.submatrix id a) (fun _ ↦ 1) hz
  refine ⟨t,fun k ↦ ?_,fun i ↦ ?_⟩
  · have h := ht k
    unfold Matches Ternary at h
    omega
  · simpa [mulVec,dotProduct,Fin.sum_univ_three] using congrFun he i

/-- The dependence suffices even if the projection has lost rank. -/
theorem compatible_of_relation (hA : A.IsTotallyUnimodular) {a : Fin 3 → ι}
    (ha : ∀ x ∈ rowSpace A, x (a 2) = x (a 0) + x (a 1)) :
    ∃ e, Compatible A (a ∘ Fin.castSucc) e := by
  obtain ⟨t,ht,he⟩ := signed_dependence hA ha
  refine ⟨t ∘ Fin.castSucc,fun k ↦ ht _,fun u hu ↦ ?_⟩
  change Ternary (activity A u (a 0) * t 0 + activity A u (a 1) * t 1)
  have hsum : activity A u (a 0) * t 0 + activity A u (a 1) * t 1 +
      activity A u (a 2) * t 2 = 0 := by
    simp only [activity,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    linear_combination u i * he i
  rw [eq_neg_of_add_eq_zero_left hsum,← mul_neg]
  exact ternary_scale (hu _) (by rcases ht 2 with h | h <;> simp [h])

theorem triangle_compatible (hA : A.IsTotallyUnimodular) {a : Fin 3 → ι}
    (ha : Triangle (rowSpace A) a) :
    ∃ e, Compatible A (a ∘ Fin.castSucc) e :=
  compatible_of_relation hA (fun _ hx ↦ ha.relation hx)

end Glue

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Linear forms on the binary markers

A form that kills the private words depends only on the markers. For an
edge or a triangle, each nonzero such form reads a single coordinate.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary.Port

variable {ι κ μ : Type} {P : Submodule (ZMod 2) (ι → ZMod 2)}
variable {V : Submodule (ZMod 2) (κ → ZMod 2)}

/-- Every nonzero functional on the marker image is a coordinate reading. -/
def Reads (P : Submodule (ZMod 2) (ι → ZMod 2)) (a : μ → ι) : Prop :=
  ∀ g : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2,
    (∀ x ∈ P, (∀ j, x (a j) = 0) → g x = 0) →
    (∀ x ∈ P, g x = 0) ∨ ∃ j, ∀ x ∈ P, g x = x (a j)

/-- Every word on the current space has a matching word in the added piece. -/
def Lifts (P : Submodule (ZMod 2) (ι → ZMod 2)) (V : Submodule (ZMod 2) (κ → ZMod 2))
    (a : μ → ι) (b : μ → κ) : Prop :=
  ∀ y ∈ V, ∃ x ∈ P, ∀ j, x (a j) = y (b j)

private theorem bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem reads_edge {i : ι} (hi : Nonloop P i) : Reads P (fun _ : Unit ↦ i) := by
  intro g hg
  obtain ⟨u,hu,he⟩ := hi 1
  have h (x) (hx : x ∈ P) : g x = x i * g u := by
    have hz := hg (x - x i • u) (P.sub_mem hx (P.smul_mem _ hu)) (by simp [he])
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hz
  rcases bit (g u) with hz | ho
  · exact Or.inl (fun x hx ↦ by simpa [hz] using h x hx)
  · exact Or.inr ⟨(),fun x hx ↦ by simpa [ho] using h x hx⟩

theorem reads_triangle {a : Fin 3 → ι} (ha : Triangle P a) : Reads P a := by
  intro g hg
  obtain ⟨u,hu,hu₀,hu₁,_⟩ := (ha.2 1 0 1).mpr (by simp)
  obtain ⟨v,hv,hv₀,hv₁,_⟩ := (ha.2 0 1 1).mpr (by simp)
  have h (x) (hx : x ∈ P) : g x = x (a 0) * g u + x (a 1) * g v := by
    let w := x - (x (a 0) • u + x (a 1) • v)
    have hw : w ∈ P := P.sub_mem hx (P.add_mem (P.smul_mem _ hu) (P.smul_mem _ hv))
    have h₀ : w (a 0) = 0 := by simp [w,hu₀,hv₀]
    have h₁ : w (a 1) = 0 := by simp [w,hu₁,hv₁]
    have h₂ : w (a 2) = 0 := by rw [ha.relation hw,h₀,h₁,add_zero]
    have hz := hg w hw (by intro j; fin_cases j <;> assumption)
    simpa only [w,map_sub,map_add,map_smul,smul_eq_mul,sub_eq_zero] using hz
  rcases bit (g u) with x₀ | x₁ <;> rcases bit (g v) with y₀ | y₁
  · exact Or.inl (fun x hx ↦ by simpa [x₀,y₀] using h x hx)
  · exact Or.inr ⟨1,fun x hx ↦ by simpa [x₀,y₁] using h x hx⟩
  · exact Or.inr ⟨0,fun x hx ↦ by simpa [x₁,y₀] using h x hx⟩
  · exact Or.inr ⟨2,fun x hx ↦ by simpa [x₁,y₁,ha.relation hx] using h x hx⟩

theorem lifts_edge {i : ι} (hi : Nonloop P i) (j : κ) :
    Lifts P V (fun _ : Unit ↦ i) (fun _ ↦ j) := by
  intro y _
  obtain ⟨x,hx,h⟩ := hi (y j)
  exact ⟨x,hx,fun _ ↦ h⟩

theorem lifts_triangle {a : Fin 3 → ι} {b : Fin 3 → κ} (ha : Triangle P a)
    (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) : Lifts P V a b := by
  intro y hy
  obtain ⟨x,hx,h₀,h₁,h₂⟩ := (ha.2 _ _ _).mpr (hb y hy)
  exact ⟨x,hx,by intro j; fin_cases j <;> assumption⟩

end GroupOptimization.DeltaModularIP.Shared.Binary.Port

/-! # Zero extension to the original ground set -/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

/-- Keep the given words on the shore and set every other entry to zero. -/
def padded {ι : Type} (S : Set ι) (U : Submodule ℚ (S → ℚ)) := cutSum S U ⊥

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Simultaneous repair of sparse binary equations

The terminal charge uses width three. Here the width
is arbitrary, and both codimensions are kept separately for the reverse steps.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Binary

/-- Codimension of the intersection in the first space. -/
noncomputable def deficit {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (U R : Submodule K E) : ℕ :=
  finrank K U - finrank K ↥(U ⊓ R)

variable {ι : Type}

/-- An equation has width at most `k` if it vanishes whenever the entries
on some set of at most `k` labels vanish. -/
def SparseEquation (k : ℕ) (f : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∃ S : Finset ι, S.card ≤ k ∧ ∀ x, (∀ a ∈ S, x a = 0) → f x = 0

/-- Force zero entries on `S`, retaining all labels. -/
def pin (R : Submodule (ZMod 2) (ι → ZMod 2)) (S : Finset ι) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  R ⊓ LinearMap.ker (restrictCoords (ZMod 2) (S : Set ι))

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # The cost of replacing one shore

The minimum-size argument uses the sum of both
codimensions so that independent pieces contribute additively.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

/-- Both sides pay the codimension of the intersection. -/
noncomputable def codimSum {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (U V : Submodule K E) : ℕ :=
  deficit U V + deficit V U

/-- Minimum sum of codimensions over regular comparisons on the same labels. -/
noncomputable def regularCost {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ :=
  sInf {k : ℕ | ∃ R, Regular R ∧ codimSum U R = k}

end GroupOptimization.DeltaModularIP.Shared.Binary

/-!
# Restoring regular comparisons through nested binary gluings

The terminal space is expanded by adding regular pieces, optionally
matching one marker or an ordered triangle of markers. Arbitrary
coordinate readings allow deletion, relabelling and parallel copies,
including subsequent use of a surviving marker. The estimates do not
depend on the number of operations.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Replication

variable {ι : Type}

/-- Every short linear equation valid on U also holds on the comparison R. -/
def Covers (k : ℕ) (U R : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  ∀ f, SparseEquation k f → U ≤ LinearMap.ker f → R ≤ LinearMap.ker f

/-- Binary operations for the reverse steps.
The actual triangle on the current space can have smaller rank. -/
inductive Expansion (C : Submodule (ZMod 2) (ι → ZMod 2)) :
    {κ : Type} → Submodule (ZMod 2) (κ → ZMod 2) → Prop where
  | refl : Expansion C C
  | read {κ η : Type} [Finite κ] {U : Submodule (ZMod 2) (κ → ZMod 2)}
      (h : Expansion C U) (f : η → κ) : Expansion C (copies U f)
  | independent {κ η : Type} [Finite κ] [Finite η] {U : Submodule (ZMod 2) (κ → ZMod 2)}
      (h : Expansion C U) {P : Submodule (ZMod 2) (η → ZMod 2)} (hp : Regular P) :
      Expansion C (directSum P U)
  | edge {κ η : Type} [Finite κ] [Finite η] {U : Submodule (ZMod 2) (κ → ZMod 2)}
      (h : Expansion C U) {P : Submodule (ZMod 2) (η → ZMod 2)} (hp : Regular P)
      {i : η} (hi : Nonloop P i) (j : κ) :
      Expansion C (matching P U (fun _ : Unit ↦ i) (fun _ ↦ j))
  | triangle {κ η : Type} [Finite κ] [Finite η] {U : Submodule (ZMod 2) (κ → ZMod 2)}
      (h : Expansion C U) {P : Submodule (ZMod 2) (η → ZMod 2)} (hp : Regular P)
      {a : Fin 3 → η} (ha : Triangle P a) {b : Fin 3 → κ}
      (hb : ∀ y ∈ U, y (b 2) = y (b 0) + y (b 1)) :
      Expansion C (matching P U a b)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Linear width of a coordinate space

The width of an ordering is the largest cut order of one of its prefixes.
The same definition works over every field, including the binary field.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Replication

variable {K ι : Type} [Field K] [Fintype ι]

def LinearAtMost (U : Submodule K (ι → K)) (w : ℕ) : Prop :=
  ∃ e : ι ≃ Fin (Fintype.card ι), ∀ k : ℕ, cutOrder U {i | (e i).val < k} ≤ w

noncomputable def linearWidth (U : Submodule K (ι → K)) : ℕ :=
  sInf {w | LinearAtMost U w}

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # An optimal ordering and cuts of prescribed sizes -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module

variable {K ι : Type} [Field K] [Fintype ι]
variable (U : Submodule K (ι → K))

theorem linearAtMost_finrank : LinearAtMost U (finrank K U) :=
  ⟨Fintype.equivFin ι,fun _ ↦ cutOrder_le_finrank U _⟩

theorem linearAtMost_linearWidth : LinearAtMost U (linearWidth U) :=
  Nat.sInf_mem (s := {w | LinearAtMost U w}) ⟨_,linearAtMost_finrank U⟩

theorem linearWidth_le_iff {w : ℕ} : linearWidth U ≤ w ↔ LinearAtMost U w := by
  obtain ⟨e,he⟩ := linearAtMost_linearWidth U
  exact ⟨fun h ↦ ⟨e,fun k ↦ (he k).trans h⟩,Nat.sInf_le (s := {w | LinearAtMost U w})⟩

theorem linearWidth_le_finrank : linearWidth U ≤ finrank K U :=
  (linearWidth_le_iff U).mpr (linearAtMost_finrank U)

theorem linearWidth_le_card : linearWidth U ≤ Nat.card ι := by
  apply (linearWidth_le_finrank U).trans
  simpa only [Nat.card_eq_fintype_card,finrank_pi] using U.finrank_le

@[simp] theorem linearWidth_dual : linearWidth (dual U) = linearWidth U := by
  simp only [linearWidth,LinearAtMost,cutOrder_dual]

/-- In the optimal ordering the prefix of length `k` has exactly `k`
labels. This includes both the empty prefix and the entire label set. -/
theorem linearWidth_bisect (k : ℕ) (hk : k ≤ Nat.card ι) :
    ∃ S : Set ι, Nat.card S = k ∧ cutOrder U S ≤ linearWidth U := by
  obtain ⟨e,he⟩ := linearAtMost_linearWidth U
  rw [Nat.card_eq_fintype_card] at hk
  let S : Set ι := {i | (e i).val < k}
  refine ⟨S,?_,he k⟩
  let f : S ≃ Fin k :=
    { toFun := fun i ↦ ⟨(e i.val).val,i.property⟩
      invFun := fun j ↦ ⟨e.symm (j.castLE hk),by
        change (e (e.symm _)).val < k
        rw [e.apply_symm_apply]
        exact j.isLt⟩
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun j ↦ Fin.ext (congrArg (@Fin.val (Fintype.card ι))
        (e.apply_symm_apply (j.castLE hk))) }
  exact (Nat.card_congr f).trans (Nat.card_fin k)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Compressing the order on surviving labels

Number an injected subset by its induced order. Every new prefix is
the preimage of an old prefix. Thus a pointwise comparison of cuts
along an injection gives a comparison of linear widths.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]

theorem exists_prefix_order {n : ℕ} (f : ι → Fin n) (hf : Function.Injective f) :
    ∃ e : ι ≃ Fin (Fintype.card ι), ∀ k : ℕ, ∃ l : ℕ,
      ∀ i, (e i).val < k ↔ (f i).val < l := by
  let := LinearOrder.lift' f hf
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  refine ⟨e.toEquiv,fun k ↦ ?_⟩
  by_cases hk : k < Fintype.card ι
  · let j : Fin (Fintype.card ι) := ⟨k,hk⟩
    refine ⟨(f (e.symm j)).val,fun i ↦ ?_⟩
    change e i < j ↔ i < e.symm j
    rw [← e.lt_iff_lt (x := i),e.apply_symm_apply]
  · exact ⟨n,fun i ↦ iff_of_true ((e i).isLt.trans_le (not_lt.mp hk)) (f i).isLt⟩

theorem linearWidth_le_of_cuts {U : Submodule K (ι → K)} {V : Submodule K (κ → K)}
    (f : κ → ι) (hf : Function.Injective f) (h : ∀ X, cutOrder V (f ⁻¹' X) ≤ cutOrder U X) :
    linearWidth V ≤ linearWidth U := by
  obtain ⟨e,he⟩ := linearAtMost_linearWidth U
  obtain ⟨g,hg⟩ := exists_prefix_order (e ∘ f) (e.injective.comp hf)
  refine (linearWidth_le_iff V).mpr ⟨g,fun k ↦ ?_⟩
  obtain ⟨l,hl⟩ := hg k
  rw [show {i | (g i).val < k} = f ⁻¹' {i | (e i).val < l} from Set.ext hl]
  exact (h _).trans (he l)

variable (U : Submodule K (ι → K)) (S : Set ι) [Fintype S]

theorem linearWidth_project_le : linearWidth (project U S) ≤ linearWidth U :=
  linearWidth_le_of_cuts Subtype.val Subtype.val_injective (fun X ↦ cutOrder_project_le U S X)

theorem linearWidth_section_le : linearWidth (sectionSpace U S) ≤ linearWidth U :=
  linearWidth_le_of_cuts Subtype.val Subtype.val_injective (fun X ↦ cutOrder_section_le U S X)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Existence and stability of closest regular binary spaces -/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module Matrix

variable {ι : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}

theorem regular_bot : Regular (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) := by
  refine ⟨0,0,emptyRows_isTotallyUnimodular _,?_⟩
  simp [rowSpace]

theorem exists_closest (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ R, Regular R ∧ distance U R = regularDistance U := by
  have h : {k : ℕ | ∃ R, Regular R ∧ distance U R = k}.Nonempty :=
    ⟨_,⊥,regular_bot,rfl⟩
  exact Nat.sInf_mem h

theorem Regular.bound (h : Regular V) (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    regularDistance U ≤ distance U V :=
  Nat.sInf_le (s := {k : ℕ | ∃ R, Regular R ∧ distance U R = k}) ⟨V,h,rfl⟩

theorem regularDistance_le_iff {a : ℕ} :
    regularDistance U ≤ a ↔ ∃ R, Regular R ∧ distance U R ≤ a := by
  obtain ⟨R,hr,he⟩ := exists_closest U
  exact ⟨fun h ↦ ⟨R,hr,he.trans_le h⟩,fun ⟨_,h,hb⟩ ↦ (h.bound U).trans hb⟩

theorem regularDistance_le_finrank (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    regularDistance U ≤ finrank (ZMod 2) U := by
  apply (regular_bot.bound U).trans
  rw [distance,finrank_bot,max_eq_left (Nat.zero_le _)]
  exact Nat.sub_le _ _

theorem Regular.zero (h : Regular U) : regularDistance U = 0 :=
  Nat.eq_zero_of_le_zero ((h.bound U).trans_eq (distance_self U))

variable [Fintype ι]

theorem regularDistance_eq_zero_iff : regularDistance U = 0 ↔ Regular U := by
  obtain ⟨R,hr,he⟩ := exists_closest U
  exact ⟨fun h ↦ (distance_eq_zero_iff U R).mp (he.trans h) ▸ hr,Regular.zero⟩

/-- Perturbing the input by k costs at most k in the comparison bound. -/
theorem regularDistance_triangle (U V : Submodule (ZMod 2) (ι → ZMod 2)) :
    regularDistance U ≤ distance U V + regularDistance V := by
  obtain ⟨R,hr,he⟩ := exists_closest V
  rw [← he]
  exact (hr.bound U).trans (distance_triangle U V R)

end GroupOptimization.DeltaModularIP.Shared.Binary
