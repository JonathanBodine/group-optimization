import GeneralDeltaChallenges.WallRegionSites
import GeneralDeltaIP.WallRegionFew.Results
import GeneralDeltaIP.WallRegionIndependent.Results
import GeneralDeltaIP.WallRegionZero.Results
import GeneralDeltaIP.TrackWall.Results

/-! # Packing and the number of sites in a union of boxes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem few : Few := few_of_tests isZero independent

theorem count : Count := by
  intro a r A S cov
  have lift (u : S) : ∃ v : A, far a u.val v.val := by
    obtain ⟨v,hv,h⟩ := cov _ u.property
    exact ⟨⟨v,hv⟩,h⟩
  choose v hv using lift
  unfold far within close at hv
  let f : S → A × Fin (2*a+1) × Fin (2*a+1) := fun u ↦
    (v u, ⟨col u.val + a - col (v u).val, by have := hv u; omega⟩,
      ⟨row u.val + a - row (v u).val, by have := hv u; omega⟩)
  have inj : Injective f := by
    intro u w eq
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at eq
    have hu := hv u
    have hw := hv w
    obtain ⟨e,hx,hy⟩ := eq
    rw [e] at hu hx hy
    exact Subtype.ext ((wallPoints r).2.2 _ _ (by omega) (by omega))
  simpa only [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective _ inj

end GroupOptimization.GeneralDeltaIP.WallRegion
