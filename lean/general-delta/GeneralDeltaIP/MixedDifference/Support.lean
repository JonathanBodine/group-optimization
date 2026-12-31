import GeneralDeltaIP.MixedDifference.Screen

/-! # A surviving term of top degree uses precisely one element of each slot -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]
variable {d : ℕ} {f : Finset V → K} {B : Finset V} {J : Finset I} {D : I → Finset V}

omit [DecidableEq V] [DecidableEq I] in
theorem Hits.choose' {S : Finset V} (h : Hits J D S) (ha : Apart J D) :
    ∃ g : ↥J → V, Function.Injective g ∧ ∀ i, g i ∈ S ∧ g i ∈ D i.val := by
  choose g hg hg' using fun i : ↥J => h i.val i.property
  refine ⟨g, ?_, fun i => ⟨hg i, hg' i⟩⟩
  intro i j e
  by_contra hn
  have hd := ha _ i.property _ j.property (fun he => hn (Subtype.ext he))
  exact disjoint_left.mp hd (hg' i) (e.symm ▸ hg' j)

omit [DecidableEq I] in
theorem Hits.count {S : Finset V} (h : Hits J D S) (ha : Apart J D) :
    J.card ≤ S.card ∧ (S.card ≤ J.card →
      S ⊆ J.biUnion D ∧ ∀ i ∈ J, ∃ v, S ∩ D i = {v}) := by
  obtain ⟨g, hg, hr⟩ := h.choose' ha
  have hs : univ.image g ⊆ S := image_subset_iff.mpr fun i _ => (hr i).1
  have hc : (univ.image g).card = J.card := by simp [card_image_of_injective _ hg]
  refine ⟨hc ▸ card_le_card hs, fun he => ?_⟩
  have hS := eq_of_subset_of_card_le hs (he.trans hc.ge)
  constructor
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hS.symm ▸ hv)
    exact mem_biUnion.mpr ⟨i.val, i.property, (hr i).2⟩
  intro i hi
  refine ⟨g ⟨i,hi⟩, ?_⟩
  apply Subset.antisymm
  · intro v hv
    obtain ⟨hvs, hvd⟩ := mem_inter.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hS.symm ▸ hvs)
    by_cases h : j.val = i
    · exact mem_singleton.mpr (congrArg g (Subtype.ext h))
    exact False.elim (disjoint_left.mp (ha _ j.property _ hi h) (hr j).2 hvd)
  exact singleton_subset_iff.mpr (mem_inter.mpr (hr _))

theorem extraSlot : ExtraSlot := by
  intro V I K _ _ _ d f B J D hf hd ha
  obtain ⟨w, hw, he⟩ := hf
  rw [funext he, sift]
  apply sum_eq_zero
  intro S _
  split
  next hh => exact hw S (hd.trans_le (hh.count ha).1)
  rfl

theorem anchorFree : AnchorFree := by
  intro V I K _ _ _ _ f B D hf ha hB
  obtain ⟨w, hw, he⟩ := hf
  have hs : univ.biUnion D ⊆ B := biUnion_subset.mpr fun i _ => hB i
  rw [funext he, top, sift, sift]
  symm
  apply sum_subset (powerset_mono.mpr hs)
  intro S _ hn
  split
  next hh =>
    apply hw
    by_contra! he
    exact hn (mem_powerset.mpr ((hh.count ha).2 (by simpa using he)).1)
  rfl

end GroupOptimization.GeneralDeltaIP.PolyHit
