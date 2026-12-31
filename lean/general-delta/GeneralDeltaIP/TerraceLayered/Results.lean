import GeneralDeltaChallenges.TerraceJoins
import GeneralDeltaIP.TerraceTraverse.Results
import GeneralDeltaIP.TerraceClear.Results
import GeneralDeltaIP.TerraceAdjust.Results
import GeneralDeltaIP.ScenerySite.Results

/-! # The levels alternative with the height measured in grid vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem traverse : Traverse := traverseOf clear

theorem fanned : Fanned := fannedOf traverse

theorem site : Site := by
  rintro E _ n _ S s w m ⟨V,_,d,G,p,D,H,U,f,o,t,R,rfl,div,lv⟩ size
  exact Scenery.site G S p D div (.inl
    (fanned G S p H U _ o t R s w (adjust G S p H U f o t R lv) size))

end GroupOptimization.GeneralDeltaIP.Terrace
