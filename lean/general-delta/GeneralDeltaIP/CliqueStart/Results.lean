import GeneralDeltaIP.CliqueStart.Represent
import GeneralDeltaIP.CliqueStart.Potentials
import GeneralDeltaChallenges.CliqueUndo
import GeneralDeltaIP.CliqueVertices.Results
import GeneralDeltaIP.CliqueSingles.Results
import GeneralDeltaIP.CliqueRepair.Full

/-! # Singleton cells when the clique spans -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

theorem toGraph : ToGraph := toGraph_of_vertices allPairs freeVertices

theorem startWithBudget : StartWithBudget := by
  intro D b repairAt E _ U n q cap pos full
  have : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  obtain ⟨L,hl,rfl⟩ := cap
  obtain ⟨B,a,pot,top,det⟩ := completePotentials _ n q full
  obtain ⟨W,le,dim,const,pair⟩ := repairAt L B a hl pot top
  have d : distance B W ≤ b := by
    rw [distance_comm,distance_of_le le]
    omega
  have dw := (distance_map_le B W (phys E (Fin n))).trans d
  rw [pot.columns] at dw
  exact singletons _ _ _ b ((Submodule.map_mono le).trans_eq pot.columns) dw
    (toGraph W (fun x hx ↦ det x (le hx)) const pair)

theorem start : Start := by
  intro D h
  obtain ⟨b,ok⟩ := repair D h
  exact ⟨b,startWithBudget D b ok⟩

end GroupOptimization.GeneralDeltaIP.Clique
