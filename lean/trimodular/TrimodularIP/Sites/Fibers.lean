import TrimodularIP.Sites.Projection

/-! # Site supports and cone fibers

The footprint is taken in the fixed site set I. As in §5, lifts are
primitive rays, not arbitrary points on the unit fiber.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S T : Finset ι} {i j : ι} {r : Fin n → ℤ} {x : Fin n → ℝ}

def footprint (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (r : Fin n → ℤ) :=
  I.filter fun i ↦ (D *ᵥ r) i ≠ 0

def fiber (D : Matrix ι (Fin n) ℤ) (I S : Finset ι) : Set (Fin n → ℝ) :=
  {x | 0 ≤ realMat D *ᵥ x ∧ ∀ i ∈ I, (realMat D *ᵥ x) i = bit S i}

def IsLift (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (i : ι) (r : Fin n → ℤ) : Prop :=
  PositionRay D r ∧ footprint D I r = {i}

def Lifts (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (i : ι) : Set (Fin n → ℝ) :=
  {x | ∃ r, IsLift D I i r ∧ realVec r = x}

def NoTwo (D : Matrix ι (Fin n) ℤ) (I : Finset ι) : Prop :=
  ∀ r, PositionRay D r → (footprint D I r).card ≠ 2

def Marked (D : Matrix ι (Fin n) ℤ) (I S : Finset ι) : Prop :=
  S.card = 3 ∧ ∃ r, PositionRay D r ∧ footprint D I r = S

def NoMulti (D : Matrix ι (Fin n) ℤ) (I S : Finset ι) : Prop :=
  ∀ r, PositionRay D r → footprint D I r ⊆ S → (footprint D I r).card ≤ 1

omit [Fintype ι] in
theorem mem_footprint : i ∈ footprint D I r ↔ i ∈ I ∧ (D *ᵥ r) i ≠ 0 := mem_filter

theorem reading_bit (h : LocalData D F γ I) (hr : PositionRay D r) (hi : i ∈ I) :
    (realMat D *ᵥ realVec r) i = bit (footprint D I r) i := by
  rw [← realVec_mulVec]
  rcases hr.binary h.rows.tu i with e|e <;> simp [bit,mem_footprint,hi,e]

theorem ray_fiber (h : LocalData D F γ I) (hr : PositionRay D r) (hs : S ⊆ I) :
    realVec r ∈ fiber D I S ↔ footprint D I r = S := by
  constructor
  · intro hx
    ext i
    by_cases hi : i ∈ I
    · have e := (reading_bit h hr hi).symm.trans (hx.2 _ hi)
      by_cases he : i ∈ S <;> simp [bit,he] at e ⊢ <;> exact e
    simp [mem_footprint,hi,show i ∉ S from fun h ↦ hi (hs h)]
  · intro he
    exact ⟨hr.nonneg,fun i hi ↦ by rw [reading_bit h hr hi,he]⟩

theorem lift_mem (h : LocalData D F γ I) (hr : IsLift D I i r) :
    realVec r ∈ fiber D I {i} :=
  ⟨hr.1.nonneg,fun j hj ↦ by rw [reading_bit h hr.1 hj,hr.2]⟩

theorem lift_exists (h : LocalData D F γ I) (hi : i ∈ I) : ∃ r, IsLift D I i r := by
  obtain ⟨hr,he⟩ := unit_eval h ⟨i,hi⟩
  exact ⟨_,hr,(ray_fiber h hr (singleton_subset_iff.mpr hi)).mp
    ⟨hr.nonneg,fun j hj ↦ by simpa [bit] using he j hj⟩⟩

theorem height (h : LocalData D F γ I) (hr : PositionRay D r) :
    ∑ i ∈ I, (D *ᵥ r) i = ((footprint D I r).card : ℤ) := by
  have he : ∑ i ∈ I, (D *ᵥ r) i = ∑ i ∈ footprint D I r, (1:ℤ) := by
    rw [footprint,sum_filter]
    apply sum_congr rfl
    intro i _
    rcases hr.binary h.rows.tu i with e|e <;> simp [e]
  rw [he];simp

theorem no_two (h : LocalData D F γ I) (hex : Excludes D F γ) : NoTwo D I := by
  intro r hr he
  have hc := h.character r
  rw [height h hr,he] at hc
  have ht : TargetResidue γ r := by unfold TargetResidue;omega
  exact hex r (h.rows.target_in_box hr ht) ht

theorem small (hn : NoTwo D I) (hs : S.card ≤ 3) (hu : ¬ Marked D I S) : NoMulti D I S := by
  intro r hr hsub
  have h2 := hn r hr
  have h3 := card_le_card hsub
  by_contra! h
  have he := eq_of_subset_of_card_le hsub (by omega)
  exact hu ⟨by omega,r,hr,he⟩

omit [Fintype ι] in
theorem convex_fiber (D : Matrix ι (Fin n) ℤ) (I S : Finset ι) : Convex ℝ (fiber D I S) := by
  rintro x ⟨hx,he⟩ y ⟨hy,hf⟩ a b ha hb hab
  change 0 ≤ realMat D *ᵥ _ ∧ _
  constructor
  · rw [mulVec_add,mulVec_smul,mulVec_smul]
    exact add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  intro i hi
  rw [mulVec_add,mulVec_smul,mulVec_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,he i hi,
    hf i hi,← add_smul,hab,one_smul]

theorem hull_subset (h : LocalData D F γ I) (i : ι) :
    convexHull ℝ (Lifts D I i) ⊆ fiber D I {i} := by
  apply convexHull_min _ (convex_fiber _ _ _)
  rintro _ ⟨r,hr,rfl⟩
  exact lift_mem h hr

end Projection
end GroupOptimization.TrimodularIP.Sites
