import GeneralDeltaIP.WallRegionHub.Results
import GeneralDeltaIP.WallRegionDiameter.Results

/-! # Keeping central pieces away from the perimeter -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem loc_le_sites {S : Set P.Labels} {e : P.Labels} (he : e ∈ S) :
    P.loc e ⊆ P.sites S := by
  rw [sites]
  exact fun _ h ↦ Set.mem_iUnion₂.mpr ⟨e,he,h⟩

theorem sites_mono {S D : Set P.Labels} (h : S ⊆ D) : P.sites S ⊆ P.sites D := by
  rw [sites]
  intro u hu
  obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hu
  exact loc_le_sites (h he) loc

theorem central : Central := by
  intro a m t P M _ L z s f model c mid d room X sub
  obtain ⟨deep,off⟩ := clearance a m t P c mid
  have near (i) (hi : i ∈ P.blocks z X) :
      P.sites (fiber z i) ⊆ ball c (d + reach a m) := by
    obtain ⟨e,⟨w,hw,mem⟩,rfl⟩ := hi
    have close' : far d c w := sub mem
    have inside := deep w (by unfold far within close at close' ⊢; omega)
    intro v hv
    have dist := diameter a m t P L z s f model _ w
      (loc_le_sites (show e ∈ fiber z (z e) from rfl) hw)
      (inside.mono (by omega)) v hv
    change far (d + reach a m) c v
    unfold far within close at dist close' ⊢
    omega
  constructor
  · intro i hi
    apply Set.disjoint_left.mpr
    intro e he hb
    obtain ⟨v,hv⟩ := (located a m t P e).1
    apply off _ (loc_le_sites hb hv)
    have dist : far (d + reach a m) c v := near i hi (loc_le_sites he hv)
    unfold far within close at dist ⊢
    omega
  rw [sites]
  intro v hv
  obtain ⟨e,he,mem⟩ := Set.mem_iUnion₂.mp hv
  exact near (z e) he (loc_le_sites (show e ∈ fiber z (z e) from rfl) mem)

end GroupOptimization.GeneralDeltaIP.WallRegion
