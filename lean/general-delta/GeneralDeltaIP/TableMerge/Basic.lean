import GeneralDeltaChallenges.TableChart
import GeneralDeltaIP.TableRows.Results
import GeneralDeltaIP.TableRestore.Results

/-! # Reset all pivot columns after merging the correction rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

theorem merge_of_corrections (repair : Corrections) : Merge := by
  intro E I C J inst _ p onCols tag f k ident tests
  obtain ⟨c,few,same⟩ := repair p onCols tag f k tests
  obtain ⟨u,entries,rank⟩ := rowMap c
  let d := (mask (Set.range p)ᶜ).comp u
  have at_pivot (x : Bits I) (i : I) : d x (p i) = 0 := by
    simp [d,mask]
  have id : Identity p (f-d) := by
    intro x i
    rw [LinearMap.sub_apply,Pi.sub_apply,at_pivot,sub_zero,ident]
  refine ⟨f-d,id,?_,?_⟩
  · intro j i e fail
    by_cases h : e ∈ Set.range p
    · obtain ⟨l,rfl⟩ := h
      have ne : l ≠ i := fun eq ↦ fail.2 (by rw [eq])
      rw [entry,id,Pi.single_eq_of_ne ne]
    change (f-d) (Pi.single i 1) e = 0
    rw [LinearMap.sub_apply,Pi.sub_apply,sub_eq_zero]
    change entry f i e = (Set.range p)ᶜ.indicator (entry u i) e
    rw [Set.indicator_of_mem (show e ∈ (Set.range p)ᶜ from h),entries,same i j e fail]
  rw [loss,sub_sub_cancel]
  change finrank (ZMod 2) (LinearMap.range ((mask _).comp u)) ≤ _
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans (rank.trans few)

end GroupOptimization.GeneralDeltaIP.TableEdit
