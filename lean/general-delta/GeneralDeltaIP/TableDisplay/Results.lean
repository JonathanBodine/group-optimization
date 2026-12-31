import GeneralDeltaIP.TableLocal.Results
import GeneralDeltaIP.TableParts.Results
import GeneralDeltaIP.TableMetric.Results
import GeneralDeltaIP.TableRecovery.Results

/-! # The first localization conclusion under a separated basis test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut TableCluster PotentialTable

variable {F V W I C : Type} {T : Relations.Rel F V} {k m n : ℕ}
    {own : V → W} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} {j : C × C} {x y z : W} {u v : V} {B : Set W}

theorem displayEdit : DisplayEdit := by
  intro F V W C I _ _ _ _ _ U a z own ok deep near col k o exactProjection colors outside small
  obtain ⟨injective,_,_,eq⟩ := recovery a z U exactProjection
  obtain ⟨M,H,instM,instH,p,g,t,B,id,even,few,cost,locality⟩ :=
    localEdit _ own ok deep near col k o injective colors outside small
  refine ⟨H,instH,_,t,B,full p g id,even,few,?_,toParts _ _ _ _ _ p g t id locality⟩
  have bound := (stability a z _ _).trans cost
  rwa [eq] at bound

end GroupOptimization.GeneralDeltaIP.TableRegion
