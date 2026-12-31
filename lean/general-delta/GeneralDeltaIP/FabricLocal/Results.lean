import GeneralDeltaChallenges.FabricRegular
import GeneralDeltaIP.FabricBasic.Results
import GeneralDeltaIP.DisplayOrder.Marker
import GeneralDeltaIP.PathSpace.Binary
import GeneralDeltaIP.Regularity.Closure

/-! # Regular local kernel and row spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

open Polyhedra

theorem cycles_spec : Cycles := by
  intro e D x
  cases D with
  | graphic _ G | matrix _ G => exact Triangular.cycle_iff
  | cographic _ G =>
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,fun i ↦ rfl⟩
    rintro ⟨y,h⟩
    exact ⟨y,(funext h).symm⟩

private theorem regular_cycles {e k : ℕ} (D : Display e) {slots : Fin k → Slot e}
    (shape : Signed.StrictShape slots D) : Regular (cycles D) := by
  cases D with
  | graphic _ G => exact Regular.dual ⟨_,_,incidence_tu G,rfl⟩
  | cographic _ G => exact ⟨_,_,incidence_tu G,PathTest.incidence_tension G⟩
  | matrix _ A => exact Regular.dual ⟨_,_,shape.1,rfl⟩

theorem localRegular : LocalRegular := by
  intro n b k S valid p u
  have reg := regular_cycles _ (valid.shape u)
  cases p
  · exact reg.dual
  · exact reg

theorem triangle : Triangle := by
  intro n b k S valid u j f slot w hw
  have inj := valid.distinct u j
  rw [slot] at inj
  change Injective f at inj
  have line := tripleKernel valid u j (by simp [slot,Slot.short]) 1
  rw [slot] at line
  have inK := (cycles_spec _ _).mpr line
  have h := mem_dual.mp (show w ∈ dual (cycles (S.display u)) from hw) _ inK
  have sum : ∑ i, w (f i) = 0 := by
    rw [← h]
    refine Fintype.sum_of_injective f inj _ _ ?_ ?_
    · intro a ha
      simp [Slot.uses,Set.indicator_of_notMem ha]
    intro i
    simp [Slot.uses]
  rw [Fin.sum_univ_three] at sum
  exact (by decide : ∀ a b c : Bin, a + b + c = 0 → c = a + b)
    (w (f 0)) (w (f 1)) (w (f 2)) sum

end GroupOptimization.GeneralDeltaIP.Fabric
