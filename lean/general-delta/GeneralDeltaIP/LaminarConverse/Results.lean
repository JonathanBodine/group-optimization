import GeneralDeltaIP.LaminarConverse.Basic
import GeneralDeltaIP.LaminarInverse.Results
import GeneralDeltaIP.InterpolationCyclic.Results
import GeneralDeltaIP.RepairConverse.Results

/-! # Both converse rank estimates on every basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

open Interpolation

theorem gapConverse : GapConverse := by
  intro e
  obtain ⟨k,rank⟩ := reverseLaminar e
  refine ⟨k,?_⟩
  intro E M _ _ _ Q W H d δ coord rep D _ v base
  apply (onRows (H ∘ v) D k).mp
  apply rank
  apply basisPins W H D v e base
  intro A
  have pins := PairRepair.converse _ _ rep Aᶜ
  rw [gapPins _ _ _ _ _ coord,compl_compl] at pins
  exact pins

theorem vertexConverse : VertexConverse := by
  intro E M _ _ Q W H d δ e coord rep
  apply (chartTable _ _ _).mp
  rw [← coord.2.2]
  exact repairedTables _ _ rep

theorem converse : Laminar.Converse := by
  intro e
  obtain ⟨k,gap⟩ := gapConverse e
  refine ⟨max k (12*e),?_⟩
  intro E M _ _ _ Q W H d δ coord
  constructor
  · intro rep D base v unit
    obtain ⟨V,rk,fit⟩ := vertexConverse Q W H d δ e coord rep D base v unit
    exact ⟨V,rk.trans (le_max_right _ _),fit⟩
  intro rep D base v unit
  obtain ⟨g,lam,rk⟩ := gap Q W H d δ coord rep D base v unit
  exact ⟨g,lam,rk.trans (le_max_left _ _)⟩

end GroupOptimization.GeneralDeltaIP.Laminar
