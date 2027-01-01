import GeneralDeltaIP.AstraDisk.PlanData
import GeneralDeltaIP.AstraDisk.FullContour
import GeneralDeltaIP.AstraDisk.ContourMap

/-! # The two-page drawing is available from the weak incidence witness -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

open Matrix Binary WallGraph
variable {E V F : Type} {m : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {c d : E → F} {q : Fin (m+1) → F}

lemma diskPlan [Fintype E] (h : Faces.Witness a b univ p c d q)
    (conn : Tied (first a p) (last b p) univ (active (first a p) (last b p))) :
    Plan (first a p) (last b p) (sideA c q) (sideB d) := by
  refine ⟨fun u ↦ ⟨dualCounts (diskLaw h) u,?_⟩,conn,duality (diskLaw h)⟩
  intro f flat
  have both (e) (m : Angular.incident (first a p) (last b p) u e) :
      f (sideA c q e) = f (sideB d e) := by
    rcases m with k|k
    · exact flat (e,false) (mem_ports.mpr k)
    exact flat (e,true) (mem_ports.mpr k)
  obtain ⟨z,s,k⟩ := h.around u (f ∘ Sum.inl) (fun e _ g ↦ both (.inl e) g)
  refine ⟨z,?_⟩
  rintro ⟨e,b'⟩ m
  have inc : Angular.incident (first a p) (last b p) u e := by
    have r := mem_ports.mp m
    cases b'
    · exact .inl r
    exact .inr r
  cases e with
  | inl e => exact s e trivial inc
  | inr i => exact ⟨k i inc,(both _ inc).symm.trans (k i inc)⟩

lemma drawDisk [Fintype E] (h : Faces.Witness a b univ p c d q)
    (conn : Tied (first a p) (last b p) univ (active (first a p) (last b p))) :
    ∃ L x, Cluster (first a p) (last b p) (sideA c q) (sideB d)
      (active (first a p) (last b p)) L x ∧
      Fold (first a p) (last b p) (names L) := by
  have g := diskPlan h conn
  obtain ⟨L,x,t⟩ := g.full (.inr 0,false)
  exact ⟨L,x,t,g.fold t⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
