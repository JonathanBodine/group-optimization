import GeneralDeltaIP.UnionPacking.Support
import GeneralDeltaIP.UnionPacking.Partial

/-! # A packing bound on the union of selected parts

Keep all unselected parts of a maximum partition. Replacing the
selected parts by any disjoint family on their support leaves a
partial packing, so the replacement cannot increase the count.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem unionPacking : UnionPacking := by
  intro N h m T z hz f hf A k g hg cap
  have le : ∑ j, g j ≤ ∑ i ∈ A, f i := by
    intro i
    rw [Finset.sum_apply, hf.toPartition.union_entry hz]
    split
    · exact cap i
    · rename_i hi
      exact (sum_eq_zero fun j _ ↦ (hg j).1 i hi).le
  let w : Fin k ⊕ ↥(Aᶜ : Finset (Fin m)) → Fin N → ℤ := Sum.elim g (fun j ↦ f j.val)
  have hw : ∀ j, PositiveWord T univ (w j) := by
    rintro (j | j)
    · exact ⟨fun i hi ↦ (hi (mem_univ i)).elim, (hg j).2⟩
    exact ⟨fun i hi ↦ (hi (mem_univ i)).elim, hf.binary _, hf.ker _, hf.nonempty _⟩
  have bound : ∑ j, w j ≤ z := by
    rw [Fintype.sum_sum_type]
    change (∑ j, g j) + (∑ j ∈ Aᶜ.attach, f j.val) ≤ z
    rw [Finset.sum_attach]
    exact (add_le_add_left le _).trans_eq ((sum_add_sum_compl A f).trans hf.total)
  have hcard := hf.partial_bound hz w hw bound
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_compl,
    Fintype.card_fin] at hcard
  omega

end GroupOptimization.GeneralDeltaIP.Gain
