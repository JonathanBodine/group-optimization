module

public import GroupOptimization.Positive.Trimming

/-!
# Compressing a family by membership profiles

In Paper I, Lemma 3.3, a failed scan leaves only classes whose *total* label is
in a proper character kernel. Individual labels need not be in that kernel.
We work on the ground set of classes, then lift a transversal using one representative
per class. This also handles a kernel that is not a direct summand.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] [DecidableEq ι]

/-- The union of the blocks indexed by Y, restricted to A. -/
def expand (A : Finset V) (p : V → ι) (Y : Finset ι) : Finset V :=
  A.filter fun v ↦ p v ∈ Y

omit [DecidableEq V] in
@[simp] theorem mem_expand {A : Finset V} {p : V → ι} {Y : Finset ι} {v : V} :
    v ∈ expand A p Y ↔ v ∈ A ∧ p v ∈ Y := mem_filter

omit [DecidableEq V] in
@[simp] theorem expand_empty (A : Finset V) (p : V → ι) : expand A p ∅ = ∅ := by
  ext; simp

theorem expand_union (A : Finset V) (p : V → ι) (X Y : Finset ι) :
    expand A p (X ∪ Y) = expand A p X ∪ expand A p Y := by
  ext; simp [and_or_left]

theorem expand_inter (A : Finset V) (p : V → ι) (X Y : Finset ι) :
    expand A p (X ∩ Y) = expand A p X ∩ expand A p Y := by
  ext; simp only [mem_expand, mem_inter]; tauto

/-- Total label of a block. -/
def blockSum (A : Finset V) (p : V → ι) (g : V → G) (i : ι) : G :=
  ∑ v ∈ A with p v = i, g v

omit [DecidableEq V] in
theorem sum_expand (A : Finset V) (p : V → ι) (g : V → G) (Y : Finset ι) :
    ∑ v ∈ expand A p Y, g v = ∑ i ∈ Y, blockSum A p g i :=
  (sum_fiberwise_eq_sum_filter A Y p g).symm

/-- Subgroup restriction on entire blocks. The induction hypothesis is used on the
index type and only blocks with subgroup-valued sums can enter the compressed domain. -/
theorem compress {L : Finset (Finset V)} {F : Finset V → ℝ} {g : V → G}
    (hL : UnionInterClosed L) (h0 : ∅ ∈ L) (hF : RewardSupermodular L F) (hz : F ∅ = 0)
    (hzero : ∀ X ∈ L, (∑ v ∈ X, g v) = 0 → F X ≤ 0)
    (A : Finset V) (p : V → ι) {K : AddSubgroup G} {d : ℕ}
    (ih : RewardBound ι K d) :
    ∃ P : Finset ι, P.card ≤ d ∧ ∀ X ∈ L, 0 < F X → expand A p (X.image p) = X →
      (∀ v ∈ X, blockSum A p g (p v) ∈ K) → (X.image p ∩ P).Nonempty := by
  let labels : ι → K := fun i ↦ if h : blockSum A p g i ∈ K then ⟨_, h⟩ else 0
  let ok := (A.image p).filter fun i ↦ blockSum A p g i ∈ K
  let D := ok.powerset.filter fun Y ↦ expand A p Y ∈ L
  have hD {Y : Finset ι} : Y ∈ D ↔ Y ⊆ ok ∧ expand A p Y ∈ L := by
    simp only [D, mem_filter, mem_powerset]
  have ringD : UnionInterClosed D := by
    constructor
    · intro X Y hx hy
      exact hD.mpr ⟨union_subset (hD.mp hx).1 (hD.mp hy).1,
        by rw [expand_union]; exact hL.union (hD.mp hx).2 (hD.mp hy).2⟩
    · intro X Y hx hy
      exact hD.mpr ⟨inter_subset_left.trans (hD.mp hx).1,
        by rw [expand_inter]; exact hL.inter (hD.mp hx).2 (hD.mp hy).2⟩
  have emptyD : ∅ ∈ D := hD.mpr ⟨empty_subset _, by simpa using h0⟩
  have supD : RewardSupermodular D (F ∘ expand A p) := by
    intro X Y hx hy
    simp only [Function.comp_apply, expand_union, expand_inter]
    exact hF (hD.mp hx).2 (hD.mp hy).2
  have zeroD : ∀ Y ∈ D, (∑ i ∈ Y, labels i) = 0 → F (expand A p Y) ≤ 0 := by
    intro Y hy he
    apply hzero _ (hD.mp hy).2
    rw [sum_expand]
    calc
      _ = ∑ i ∈ Y, K.subtype (labels i) := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hiK : blockSum A p g i ∈ K := (mem_filter.mp ((hD.mp hy).1 hi)).2
        simp [labels, hiK]
      _ = 0 := by rw [← map_sum, he, map_zero]
  obtain ⟨P, hP, hit⟩ := ih D (F ∘ expand A p) labels ringD emptyD supD
    (by simpa using hz) zeroD
  refine ⟨P, hP, fun X hx hfx hf hk ↦ ?_⟩
  have hsub : X ⊆ A := by
    rw [← hf]
    exact filter_subset _ _
  apply hit
  · refine hD.mpr ⟨image_subset_iff.mpr fun v hv ↦ mem_filter.mpr
      ⟨mem_image_of_mem _ (hsub hv), hk v hv⟩, ?_⟩
    rwa [hf]
  · simpa only [Function.comp_apply, hf] using hfx

/-- Membership profile of a vertex relative to R. -/
def profile (R : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  R.filter fun X ↦ v ∈ X

@[simp] theorem mem_profile {R : Finset (Finset V)} {v : V} {X : Finset V} :
    X ∈ profile R v ↔ X ∈ R ∧ v ∈ X := mem_filter

/-- Every member is a union of its whole profile classes. -/
theorem expand_profile {R : Finset (Finset V)} {X : Finset V} (hx : X ∈ R) :
    expand (cover R) (profile R) (X.image (profile R)) = X := by
  ext v
  rw [mem_expand]
  constructor
  · rintro ⟨_, hv⟩
    obtain ⟨w, hw, he⟩ := mem_image.mp hv
    have hm : X ∈ profile R v := by rw [← he]; exact mem_profile.mpr ⟨hx, hw⟩
    exact (mem_profile.mp hm).2
  · exact fun hv ↦ ⟨subset_cover hx hv, mem_image_of_mem _ hv⟩

/-- Character kernel as a subgroup of the additive label group. -/
def testKernel (χ : Test G) : AddSubgroup G where
  carrier := {x | χ.val x = 1}
  zero_mem' := χ.val.map_zero_eq_one
  add_mem' := by
    intro x y hx hy
    change χ.val x = 1 at hx
    change χ.val y = 1 at hy
    change χ.val (x + y) = 1
    rw [AddChar.map_add_eq_mul, hx, hy, one_mul]
  neg_mem' := by
    intro x hx
    change χ.val x = 1 at hx
    change χ.val (-x) = 1
    rw [AddChar.map_neg_eq_inv, hx, inv_one]

theorem testKernel_small [Fintype G] (χ : Test G) :
    2 * Fintype.card (testKernel χ) ≤ Fintype.card G := by
  obtain ⟨x, hx⟩ : ∃ x, χ.val x ≠ 1 := by
    by_contra! h
    exact χ.property (DFunLike.ext _ _ h)
  have hlt : Fintype.card (testKernel χ) < Fintype.card G :=
    Fintype.card_subtype_lt (p := fun x ↦ x ∈ testKernel χ) (x := x) hx
  have hdiv := (testKernel χ).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hdiv
  obtain ⟨c, hc⟩ := hdiv
  have : 2 ≤ c := by
    by_contra! h
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · simp at hc
    · simp at hc
      omega
  rw [hc, mul_comm 2]
  exact Nat.mul_le_mul_left _ this

end GroupOptimization.Positive
