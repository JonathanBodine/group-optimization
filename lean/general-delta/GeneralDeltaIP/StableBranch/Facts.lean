import GeneralDeltaChallenges.StableBranch
import GeneralDeltaIP.WeightedGap.Basic

/-! # Restricting to a branch and lifting its independent sets -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

theorem branchFacts {V : Type} {G : Graph V} {A B P : Finset V}
    (inside : B ⊆ A) (part : P ⊆ B) (ind : Independent G P) :
    BranchFacts G A B P := by
  have sub : remainder G A B P ⊆ A \ B := by
    intro x hx
    obtain ⟨ha, out, _⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨ha, out⟩
  refine ⟨sub, ?_, ?_, fun pack odd ↦ Pack.mono (pack.peel B inside odd) sub⟩
  · intro S hs stable
    have le := hs.trans sub
    refine ⟨union_subset (part.trans inside) (le.trans sdiff_subset), ind.combine stable ?_, ?_⟩
    · intro u hu v hv
      exact (mem_filter.mp (hs hv)).2.2 u hu
    exact disjoint_left.mpr fun _ hu hv ↦ (mem_sdiff.mp (le hv)).2 (part hu)
  · intro Y hy stable eq
    refine ⟨?_, fun _ hu _ hv ↦ stable (sdiff_subset hu) (sdiff_subset hv)⟩
    intro v hv
    obtain ⟨mem, out⟩ := mem_sdiff.mp hv
    refine mem_filter.mpr ⟨hy mem, ?_, ?_⟩
    · exact fun hb ↦ out (eq ▸ mem_inter.mpr ⟨mem, hb⟩)
    · intro u hu
      rw [← eq] at hu
      exact stable (mem_inter.mp hu).1 mem

theorem branchReduction : BranchReduction :=
  fun _ _ _ _ ↦ branchFacts

end GroupOptimization.GeneralDeltaIP.Stable
