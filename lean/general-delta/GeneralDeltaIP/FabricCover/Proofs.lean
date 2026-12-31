import GeneralDeltaChallenges.FabricView
import GeneralDeltaIP.FabricSeparate.Results
import GeneralDeltaIP.FabricLift.Results
import GeneralDeltaIP.FabricVisible.Results
import GeneralDeltaIP.FabricCases.Results
import GeneralDeltaIP.Saturation.Duality
import GeneralDeltaIP.Cap.Duality

/-! # A graphic comparison in one of the two orientations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

open Saturation

theorem marked : Marked := markedOf separate

theorem extendLocal : ExtendLocal := extendLocalOf liftCycle

theorem visibleAt : Visible := visibleOf liftCycle

private theorem exact_dual {E : Type} [Fintype E] {L : Submodule ℚ (E → ℚ)}
    {W : Submodule Bin (E → Bin)} (h : exactSide L W) : exactSide (dual L) (dual W) :=
  ⟨(Cap.rho_dual _).trans h.1,by rw [modTwo_dual,h.2]⟩

private theorem clean_dual {n : ℕ} {L : Rational n} {W : Space n} {X : Set (Fin n)}
    (h : clean L W X) : clean (dual L) (dual W) X := by
  have a := exact_dual h.1
  have b := exact_dual h.2
  rw [dual_project,dual_project] at a
  rw [dual_sectionSpace,dual_sectionSpace] at b
  exact ⟨b,a⟩

theorem ready_dual {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
    {u : Fin b} {L : Rational n} {W : Space n} (h : DisplayTree.ready L W S home u) :
    DisplayTree.ready (dual L) (dual W) S home u := by
  exact fun j inc ↦ clean_dual (h j inc)

theorem coverOf (cap : Capture) (view : Graphic) (lose : LowCost) : Cover := by
  intro n b k r S home u L A model own clean
  have val := model.1
  have bin := model.2.1
  obtain ⟨ker,row⟩ := modelWords model
  have taken := cap val own row clean
  have small : distance (modTwo L) (Binary.rowSpace A) ≤
      distance (modTwo L) (Binary.rowSpace A) + 5 := Nat.le_add_right _ _
  rcases casesOfNode val u with g|g|low'
  · exact .inl ⟨_,small,view row taken (visibleAt val bin g)⟩
  · have taken' := cap val own ker (ready_dual clean)
    exact .inr ⟨_,by rw [modTwo_dual,distance_dual]; exact small,
      view ker taken' (visibleAt val bin g)⟩
  obtain ⟨R,d,gr⟩ := lose row taken low'
  exact .inl ⟨R,(distance_triangle _ (Binary.rowSpace A) _).trans (Nat.add_le_add_left d _),gr⟩

end GroupOptimization.GeneralDeltaIP.Fabric
