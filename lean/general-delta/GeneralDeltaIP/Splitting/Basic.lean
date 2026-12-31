import GeneralDeltaIP.Splitting.Coordinates
import GeneralDeltaIP.Splitting.Sum
import GeneralDeltaIP.Saturation.Projection

/-! # Integral and binary splitting on any disjoint family of TU sections -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation Splitting

namespace Splitting

variable {ι κ : Type} [Fintype ι] [Fintype κ] {L : Submodule ℚ (ι → ℚ)}
  {X : κ → Set ι} {r : κ → ℕ} {J : ∀ i, Fin (r i) → X i}

/-- Exact binary pinning only needs the private sections to realize every
binary assignment on their chosen labels. Surjectivity gives full projection
onto the union of the private labels and hence no rank loss there. -/
theorem pinning (hd : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hs : ∀ i, Function.Surjective
      (fun x : modTwo (sectionSpace L (X i)) => fun j => x.val (J i j))) :
    sectionSpace (modTwo L) (survivors X J) = modTwo (sectionSpace L (survivors X J)) := by
  let Y := survivors X J
  symm
  apply (modTwo_sectionSpace_eq_iff L Y).mpr
  apply le_antisymm (project_modTwo_le L Yᶜ)
  intro v _
  obtain ⟨p, he⟩ := exists_matching_sum hd hs (pad Yᶜ v)
  refine mem_project.mpr ⟨∑ i, pad (X i) (p i).val, ?_, ?_⟩
  · exact (modTwo L).sum_mem fun i _ =>
      (pad_mem_iff _).mpr (modTwo_sectionSpace_le L (X i) (p i).property)
  · exact funext fun e => (he e e.property).trans (pad_val v e)

end Splitting

/-- Splitting paragraph of c388fcad589b5103. -/
theorem privateBasisSplitting : PrivateBasisSplitting := by
  intro ι κ _ _ L X _ r J hd hc hJ
  have hb := fun i => (hJ i).bijective (hc i)
  have he := pinning hd (fun i => (hb i).2.2)
  refine ⟨splits_of_bijective hd (fun i => (hb i).1) ?_ ?_,
    splits_of_bijective hd (fun i => (hb i).2) ?_ ?_, he⟩
  · exact fun _ p => (pad_integral_iff _).mpr p.property
  · exact fun _ => pad_integral_iff _
  · exact fun i p => (pad_mem_iff _).mpr (modTwo_sectionSpace_le L (X i) p.property)
  · intro y
    rw [pad_mem_iff, he]

end GroupOptimization.GeneralDeltaIP
