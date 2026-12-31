import GeneralDeltaIP.QuotientDevice.Results
import GeneralDeltaIP.QuotientDeviceFeed.Results
import GeneralDeltaIP.QuotientDeviceGraph.Results
import GeneralDeltaIP.FocusList.Results

/-! # A graphic compression of a regular space with a tangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem display : Display := by
  intro E C _ _ U t small
  obtain ⟨R,inp,ker,im⟩ := realization U t small
  have sub : fiberZero R ≤ U := by rw [ker]; exact pieces_le U t
  have cover : U ≤ R.map (phys E (C × Fin 2)) := by rw [im]; exact le_product U t
  obtain ⟨M,inst,s,f,list,zero,comp⟩ := extract U t Prod.fst R inp sub cover
  rw [im,ker] at zero
  rw [im] at list
  exact ⟨M,inst,s,f,list,zero,comp⟩

theorem inPolarity : InPolarity := by
  intro E _ U P reg orient
  obtain ⟨W,C,inst,t,pol,part,_,drawing⟩ :=
    graphicList U U 0 P reg (le_of_eq (distance_self U)) orient
  have small (c) : cutOrder W (fiber t c) ≤ 2 := by
    rcases pol with rfl|rfl
    · exact (part c).1
    rw [cutOrder_dual]
    exact (part c).1
  obtain ⟨M,mi,s,f,showing⟩ := display W t small
  exact ⟨W,C,M,inst,mi,t,s,f,pol,part,showing,graph W t s f showing drawing⟩

end GroupOptimization.GeneralDeltaIP.QuotientDevice
