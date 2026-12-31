import GeneralDeltaIP.StarAnchor.Basic

/-! # Summing exactly one normalized piece per class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

theorem assemble : Assemble := by
  intro E _ _ L pieces
  choose x mem shape using pieces
  let B := Finset.univ.filter fun f ↦ first L f f
  have eq : sign L = ∑ f ∈ B, x f f • x f := by
    funext e
    rw [Finset.sum_apply]
    obtain ⟨f,hf⟩ := first.exists L e
    rw [Finset.sum_eq_single_of_mem f (show f ∈ B from mem_filter.mpr ⟨mem_univ _,hf.self⟩)]
    · exact (hf.value _ (mem f) (by simpa only [ite_eq_left (related_self L f)] using shape f f)).symm
    intro g hg ne
    have no : ¬related L g e := fun r ↦ ne
      ((first.extend (mem_filter.mp hg).2 r.symm).unique hf)
    have zero : x g e = 0 := by simpa only [ite_eq_right no] using shape g e
    simp only [Pi.smul_apply,zero,smul_zero]
  rw [eq]
  exact Submodule.sum_mem L fun f _ ↦ L.smul_mem _ (mem f)

end GroupOptimization.GeneralDeltaIP.StarCode
