import GeneralDeltaIP.GridPorts.Selection
import GeneralDeltaIP.GridCellMinor.Results
import GeneralDeltaIP.GridGates.Results
import GeneralDeltaIP.GridProjection.Results
import GeneralDeltaIP.GridCode.Results

/-! # Paired circuits force too many points in one polarity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem portSelection : PortSelection := portSelection_of_gates bothSides leftGate rightGate

theorem forceCode : ForceCode := by
  intro n k hn hk
  obtain ⟨b,hb,select⟩ := portSelection k hk
  obtain ⟨m,h,hm,hh,force⟩ := forceBipartite n (2 * (2*k)) b hn (by omega) hb
  refine ⟨m,h,hm,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,A,B,omits,bic,ca,cb⟩ := force U P exc dir count links
  obtain ⟨u,C,D,K,L,p,r,e,ports⟩ := select V A B bic ca cb
  obtain ⟨J,proj⟩ := portProjection V u C D K L p r e ports
  exact ⟨_,u,(paddedExclusion n V J omits).1,proj⟩

theorem noCircuitFamily : NoCircuitFamily := by
  intro n hn
  obtain ⟨a,ha,sparse⟩ := density n hn
  obtain ⟨m,h,hm,hh,force⟩ := forceCode n (2*a+1) hn (by omega)
  refine ⟨m,h,hm,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,u,omits,code⟩ := force U P exc dir count links
  have := codeDensity n a _ sparse V u omits code
  nlinarith

end GroupOptimization.GeneralDeltaIP.Grid
