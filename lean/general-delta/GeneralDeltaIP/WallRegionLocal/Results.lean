import GeneralDeltaChallenges.WallRegionWords
import GeneralDeltaIP.WallRegionInside.Results

/-! # Locating all active coordinates of a retained part -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem physical_used {S : Set P.Labels} {i : P.F}
    (hi : i ∈ P.physical S) : P.q i ∈ P.partsUsed := by
  obtain ⟨d,_,hd⟩ := hi
  have inc : Sum.inl i ∈ P.labels := hd ▸ (show d.val ∈ P.labels from d.property)
  rcases inc with ⟨j,hj,eq⟩|⟨j,_,eq⟩
  · obtain rfl := Sum.inl.inj eq
    exact hj
  exact (Sum.inr_ne_inl eq).elim

theorem locality : Locality := by
  intro a m t P h used v vo hv
  obtain ⟨u,hu,w,own,hit⟩ := used
  have ne : w ≠ .inl P.o := by
    rintro rfl
    exact P.outside ((show P.o = u from own).symm ▸ hu)
  have loc := P.patch h ⟨u,hu,w,own,hit⟩
  exact ⟨inside _ _ _ _ _ P.D P.p P.l P.high P.shift u hu v
    (loc u _ ⟨w,ne,own,hit⟩ ⟨v,vo,rfl,hv⟩),
    fun z zo hz ↦ loc _ _ ⟨v,vo,rfl,hv⟩ ⟨z,zo,rfl,hz⟩⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
