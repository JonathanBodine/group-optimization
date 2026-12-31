import GeneralDeltaIP.SwitchSeparated.Results
import GeneralDeltaIP.SwitchTestBasis.Results
import GeneralDeltaIP.TableDisplay.Results

/-! # Localizing an excluded-clique display under the geometric dichotomy -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open TableRegion PotentialTable

theorem localize : Localize := by
  intro m
  obtain ⟨h,n,s,ban⟩ := obstruct m
  refine ⟨h,n,s,?_⟩
  intro F V W C E _ _ _ _ _ U a z own ok deep near col k o proj noClique colors outside geom
  obtain ⟨faith,_,even,back⟩ := recovery a z U proj
  apply displayEdit U a z own ok deep near col k o proj colors outside
  exact basisTest m h n s ban a z _ own ok deep near k faith even
    (by rw [back]; exact noClique) geom

end GroupOptimization.GeneralDeltaIP.Switch
