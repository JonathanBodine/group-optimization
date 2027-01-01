import GeneralDeltaIP.AstraPlanar.Realized
import GeneralDeltaIP.AstraPlanar.Labels
import GeneralDeltaIP.AstraPlanar.Cutoff

/-! # The exchange property (12.2) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset ResiduePatterns GroupConstrainedIP Ports
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {C : Set (Entry G)}

theorem exchangeProperty : ExchangeProperty := by
  intro G _
  refine ⟨fun _ h ↦ realizedExchange h,?_⟩
  intro C v h
  exact ⟨h.shape v,⟨h.restrict v,h.translate v,h.affine v,h.mark v,h.subgroup v⟩,h.cutoff v⟩

end GroupOptimization.GeneralDeltaIP.Astra.Planar
