import GeneralDeltaChallenges.DeviceCliqueLimit
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.GridOpp.Dual
import GeneralDeltaIP.MarkDualPanel.Results
import GeneralDeltaIP.DeviceRead.Results
import GeneralDeltaIP.RationalWallClique.Results
import GeneralDeltaIP.DeviceCliqueUndo.Results
import GeneralDeltaIP.DeviceCliqueReverse.Results

/-! # Lifting one surviving position per star and passing to the other polarity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DeviceClique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Clique

variable {E M C I : Type} {U W : Space E} {R : Space I} {P : Set E}
    {r : C → Fin 3 → E} {J : Finset C} {e : Fin 3 → E} {q : I → E}

theorem Survivor.minor (h : Survivor U q P R) : HasMinor U R :=
  (Grid.readMinor U R).mpr ⟨P,q,h.1,fun i ↦ Set.disjoint_left.mp h.2.1
    (Set.mem_range_self i),h.2.2⟩

theorem Survivor.opposite [Fintype E] [Fintype I] (h : Survivor U q P R) :
    Survivor (dual U) q (P ∪ Set.range q)ᶜ (dual R) := by
  have off (i) : q i ∉ P := Set.disjoint_left.mp h.2.1 (Set.mem_range_self i)
  refine ⟨h.1,Set.disjoint_left.mpr (fun _ hit out ↦ out (Or.inr hit)),?_⟩
  rw [← h.2.2,Mark.PanelDuality.dual_copies h.1 off]

theorem recover : Recover := by
  intro E I C _ _ U q P R r J apart even surv thin live
  have initial : Survivor ((U.comap (turn r J)).map (turn r J)) q P R := by
    rwa [even.map_comap_turn]
  obtain ⟨q',P',other⟩ := reverse_of_undo undo _ q P R r J apart (apart.free_comap U) initial thin live
  exact other.minor

theorem Lacks.minor [Fintype E] [Fintype I] {n : ℕ} (lack : Lacks n U)
    (h : HasMinor U R) : Lacks n R :=
  ⟨fun m ↦ lack.1 (h.trans m),fun m ↦ lack.2 (h.dual.trans m)⟩

theorem Lacks.change [Fintype E] {n : ℕ} (lack : Lacks n U)
    (pol : Polarity U W) : Lacks n W := by
  rcases pol with rfl|rfl
  · exact lack
  exact ⟨lack.2,by rw [dual_dual]; exact lack.1⟩

theorem edit : Edit := by
  intro E _ U W p b lack cost
  rw [distance_comm] at cost
  exact ⟨fun m ↦ lack.1 (RationalWall.nearClique _ _ _ _ cost m),
    fun m ↦ lack.2 (RationalWall.nearClique _ _ _ _ (by rwa [distance_dual]) m)⟩

end GroupOptimization.GeneralDeltaIP.DeviceClique
