import GeneralDeltaIP.PortRounding.Count
import GeneralDeltaIP.OddRemnants.Results
import GeneralDeltaIP.TracePairs.Results
import GeneralDeltaIP.LinkCover.Results

/-! # Physical linkage from a symmetric linkage in the directed lift

Adjoin the mate edge at each site as an unused-site option. Completing
a partial successor map on paths gives a permutation, in place of
extremizing a fractional matching. Only odd remnants can cost ports.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem portRounding : PortRounding := round_ports oddRemnants

theorem regularLinkage : RegularLinkage := by
  intro V I _ f D sub p pack S sheet joins
  obtain ⟨X,le,size,matching⟩ := portRounding f D sub p pack _ (linkCover _ _ sheet joins)
  obtain ⟨n,P,count,paths,dis⟩ := tracePairs f D sub S X sheet le matching
  exact ⟨n,P,by omega,paths,dis⟩

end GroupOptimization.GeneralDeltaIP.Flow
