import GeneralDeltaChallenges.PortExpand
import GeneralDeltaIP.PortMultiple.Results
import GeneralDeltaIP.Cap.Presentation

/-! # Reconstituting the private and public matrices on the same labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

theorem assemble : Assemble := by
  intro I Y _ _ E _ p D t valid A ok
  have rows (r : Fin t) := ok (A.row r) (Submodule.subset_span (Set.mem_range_self r))
  constructor
  · intro i
    refine ⟨(valid i).model _ _ ?_ ?_,(valid i).linked⟩
    · exact fun h ↦ funext fun r ↦ (rows r i).2.1 h
    exact fun h ↦ funext fun r ↦ (rows r i).2.2 h
  ext r (⟨i,j⟩|y)
  · fin_cases j
    · rfl
    · rfl
    exact (rows r i).1.symm
  rfl

theorem preserveOf (ex : Expand) : Preserve := by
  intro I Y _ _ E _ p D valid U ok
  obtain ⟨M,ind,eq⟩ := Cap.exists_presentation U
  let A := M.map (Int.castRingHom ℚ)
  change Display.space A = U at eq
  rw [← eq] at ok ⊢
  obtain ⟨good,same⟩ := assemble valid A ok
  have spec := (multipleSpectra (parts D A) (plain A) good (by rw [same]; exact ind)).2
  rwa [ex,same] at spec

theorem compressOf (rt : RoundTrip) (pr : Preserve) : Compress := by
  intro I Y _ _ E _ p D valid L fit
  obtain ⟨ok,eq⟩ := rt valid L fit
  have spec := pr valid _ ok
  rw [eq] at spec
  exact ⟨spec.1.symm,spec.2.symm⟩

end GroupOptimization.GeneralDeltaIP.PortMap
