import GroupOptimization.DeltaModularIP.Shared.TrackNet.Cohort
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

open Shared Shared.TrackNet

variable {R C S T K : Type} {N d m : ℕ} (B : ChartData R C S T)

variable (L : Strands B.A K N)

/-- Reserve separate positions for rows and gaps. The remaining points subdivide
the strand edges and have no incident column. -/
def pathsAcrossStrandCut_aux_plan : Track.Plan (asChart B) K (2*N+1) where
  place := L.strand
  pos i := ⟨2*(L.pos i).val+1, by omega⟩
  gap a c := ⟨2*(L.gap a c).val, by omega⟩
  base := L.initial
  distinct i j h eq := L.distinct _ _ h (by simp only [Fin.ext_iff] at eq ⊢; omega)
  read a i c h := (L.values a i c h).trans (by simp only [Fin.lt_def]; omega)

end
end GroupOptimization.DeltaModularIP
end
