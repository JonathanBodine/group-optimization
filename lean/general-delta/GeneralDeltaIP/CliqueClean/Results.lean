import GeneralDeltaIP.CliqueClean.Edges
import GeneralDeltaIP.CliqueDifference.Results
import GeneralDeltaIP.CliqueLift.Results

/-! # Bounding the active marks in a clean section -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Binary Cleaning
open scoped Classical

theorem cleanBound : CleanBound := by
  intro D hd
  obtain ⟨b,bound⟩ := differenceBound D hd
  refine ⟨b,?_⟩
  rintro E M _ _ L B q cap P _ ⟨S,rfl⟩ clean
  have sep := separates B S clean
  obtain ⟨p,eq⟩ := differences P S sep
  obtain ⟨K,le,red⟩ := Lifting.pin L (pins S)ᶜ
  exact (active_le B S).trans (bound K (potentials B S) p (le.trans cap)
    (one_mem P S) sep (by rwa [red]))

end GroupOptimization.GeneralDeltaIP.Clique
