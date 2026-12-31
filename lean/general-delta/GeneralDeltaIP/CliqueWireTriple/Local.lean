import GeneralDeltaChallenges.CliqueWire
import GeneralDeltaIP.CliqueContacts.Results
import GeneralDeltaIP.CliqueThreeSections.Results
import GeneralDeltaIP.CliqueTriple.Results
import GeneralDeltaIP.CliqueSection.Results
import GeneralDeltaIP.CliqueRelease.Results

/-! # Contact and release data on each private space -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function

theorem threeSections : ThreeSections := threeSections_of_tests threeTests findSection

variable {E M : Type} [Fintype E] [Fintype M] {k l : ℕ} {U A W : Space E}
    {Q : Set E} {tag : E → E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}

/-- A nonempty tag fiber is a component with at most three public contacts. -/
theorem SplitDisplay.local_data (disp : SplitDisplay U Q l tag A W f g) (i : E)
    (hit : (tag ⁻¹' {i}).Nonempty) :
    Component A (tag ⁻¹' {i}) ∧ (boundary A tag f i).ncard ≤ 3 ∧
    ∀ x ∈ privateSpace A tag i, ∑ v, f x v = 0 := by
  obtain ⟨e,(eq : tag e = i)⟩ := hit
  refine ⟨eq ▸ disp.indecomposable e,?_,fun x hx ↦ disp.cells.2.1 x hx.1⟩
  obtain ⟨D,small,sub⟩ := disp.cells.2.2 i
  rw [Nat.card_coe_set_eq] at small
  refine (Set.ncard_le_ncard ?_).trans small
  rintro v ⟨_,⟨x,hx,rfl⟩,live⟩
  exact sub x hx.1 (Pair.mem_onSet.mp hx).2 live

namespace WireTriple

/-- Each choice of scalar lifts gives three released readings at the selected root.
An empty tag has no links and needs no pins. -/
theorem local_release [Nonempty E] (disp : SplitDisplay U Q l tag A W f g)
    (i : E) (r : M) (root : (boundary A tag f i).Nonempty → r ∈ boundary A tag f i)
    (β : Fin k) (a : Bits M →ₗ[ZMod 2] ZMod 2)
    (lift : LiftsBit (privateSpace A tag i) f g β a) :
    ∃ h : Fin 3 → Reading M k,
      (∀ t, ∃ J slot, Released (privateSpace A tag i) (tag ⁻¹' {i}) f g r (h t) J slot) ∧
      ∀ y ∈ (privateSpace A tag i).map f, ∑ t, h t y β = a y := by
  let X := privateSpace A tag i
  rcases (tag ⁻¹' {i}).eq_empty_or_nonempty with empty | hit
  · have zero (x : Bits E) (hx : x ∈ X) : x = 0 := by
      have sub := (Pair.mem_onSet.mp (show x ∈ Pair.onSet A (tag ⁻¹' {i}) from hx)).2
      rw [empty] at sub
      exact funext fun j ↦ by_contra fun ne ↦ sub (show j ∈ support x from ne)
    refine ⟨fun _ ↦ 0,fun _ ↦ ⟨∅,fun _ ↦ i,Set.empty_subset _,
      fun x hx _ ↦ zero x hx,?_⟩,?_⟩
    · rintro j ⟨_,⟨x,hx,rfl⟩,nz⟩
      rw [zero x hx,map_zero] at nz
      exact (nz rfl).elim
    · rintro _ ⟨x,hx,rfl⟩
      simp [zero x hx]
  obtain ⟨comp,small,even⟩ := disp.local_data i hit
  obtain ⟨rank,_,pairs⟩ := contactPairs A _ comp f even small
  have rule : LabelRule X f r := by
    refine ⟨root,even,fun j hj ne ↦ ?_⟩
    obtain ⟨x,hx,eq⟩ := pairs r (root ⟨j,hj⟩) j hj ne.symm
    exact ⟨x,hx.1,eq⟩
  obtain ⟨D,h,gain,sum⟩ := threeSections A _ comp f g β a rank lift
  exact ⟨h,fun t ↦ release X _ (D t) f g r (h t) rule (gain t),sum⟩

end WireTriple

end GroupOptimization.GeneralDeltaIP.Clique
