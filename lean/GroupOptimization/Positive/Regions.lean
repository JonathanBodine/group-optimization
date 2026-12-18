module

public import GroupOptimization.Positive.Selection
public import GroupOptimization.Positive.Layers

/-!
# Disjoint deletion regions

Paper I, Lemma 3.3. Inside a region all classes except its chosen profile have
labels killed by the assigned character. We partition by whole classes so that
the character is applied *after* forming each block sum.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G]
variable {R L : Finset (Finset V)} {F : Finset V → ℝ} {g : V → G}

/-- A vertex is lost on excluding w exactly when every member containing it contains w. -/
theorem missing_iff {v w : V} :
    v ∉ cover (avoid R {w}) ↔ profile R v ⊆ profile R w := by
  constructor
  · intro h X hx
    obtain ⟨hX, hv⟩ := mem_profile.mp hx
    apply mem_profile.mpr
    refine ⟨hX, ?_⟩
    by_contra hw
    exact h (mem_cover.mpr ⟨X, mem_avoid.mpr ⟨hX, disjoint_singleton_right.mpr hw⟩, hv⟩)
  · intro h hv
    obtain ⟨X, hx, hX⟩ := mem_cover.mp hv
    obtain ⟨hxR, hdis⟩ := mem_avoid.mp hx
    exact disjoint_singleton_right.mp hdis (mem_profile.mp (h (mem_profile.mpr ⟨hxR, hX⟩))).2

/-- Profile classes missed by the i-th set and no other set. -/
def exclusive (R : Finset (Finset V)) (f : ι → V) (i : ι) : Finset (Finset (Finset V)) :=
  ((cover R).image (profile R)).filter fun A ↦
    A ⊆ profile R (f i) ∧ ∀ j, i ≠ j → ¬ A ⊆ profile R (f j)

/-- A region is the union of exactly its exclusive classes. -/
theorem region_expand {f : ι → V} {Q : Finset V}
    (hq : ∀ v, v ∈ Q ↔ v ∈ cover R ∧ ∀ i j,
      v ∉ cover (avoid R {f i}) → v ∉ cover (avoid R {f j}) → i = j) (i : ι) :
    Q \ cover (avoid R {f i}) = expand (cover R) (profile R) (exclusive R f i) := by
  ext v
  rw [mem_sdiff, hq, missing_iff, mem_expand, exclusive, mem_filter]
  constructor
  · rintro ⟨⟨hv, hu⟩, hi⟩
    exact ⟨hv, mem_image_of_mem _ hv, hi, fun j hne hj ↦
      hne (hu i j (missing_iff.mpr hi) (missing_iff.mpr hj))⟩
  · rintro ⟨hv, _, hi, rest⟩
    have he : ∀ j, v ∉ cover (avoid R {f j}) → i = j :=
      fun j hj ↦ Classical.byContradiction fun hne ↦ rest j hne (missing_iff.mp hj)
    exact ⟨⟨hv, fun j k hj hk ↦ (he j hj).symm.trans (he k hk)⟩, hi⟩

/-- The i-th chosen class is the unique detectable class of its region. -/
theorem Tight.detect {f : Test G × Bool → V} (h : Tight R (Visible R g) f)
    (i : Test G × Bool) :
    (∑ A ∈ exclusive R f i, blockSum (cover R) (profile R) g A) ∉ testKernel i.1 := by
  have hi : profile R (f i) ∈ exclusive R f i :=
    mem_filter.mpr ⟨mem_image_of_mem _ (h.mem i), Subset.rfl, h.anti i⟩
  intro hsum
  rw [← add_sum_erase _ _ hi] at hsum
  have hrest : (∑ A ∈ (exclusive R f i).erase (profile R (f i)),
      blockSum (cover R) (profile R) g A) ∈ testKernel i.1 := by
    refine (testKernel i.1).sum_mem fun A ha ↦ ?_
    obtain ⟨hne, hA⟩ := mem_erase.mp ha
    obtain ⟨him, hsub, he⟩ := mem_filter.mp hA
    obtain ⟨v, hv, rfl⟩ := mem_image.mp him
    by_contra hv'
    exact hne (h.minimal i v hv hsub he hv')
  apply h.seen i
  simpa only [add_sub_cancel_right] using (testKernel i.1).sub_mem hsum hrest

end GroupOptimization.Positive
