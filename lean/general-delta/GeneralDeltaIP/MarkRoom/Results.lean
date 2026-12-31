import GeneralDeltaIP.MarkRoom.Single
import GeneralDeltaIP.MarkSites.Results
import GeneralDeltaIP.MarkExhibitPaint.Results

/-! # Simultaneous contraction of all rooms -/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset

theorem realizeRooms : RealizeRooms := by
  intro ι C V _ _ _ n G cog e a τ W R net rooms
  choose S f b free target exterior joined apart whereAt using fun i ↦
    Rooms.single (net.form (τ i)) (rooms.config i) (fun u hu ↦ rooms.clear i u hu i)
  have sites : Sites G W S := by
    refine ⟨rooms.small,joined,apart,?_⟩
    rintro i k j l ne u ⟨hu,hv⟩
    rcases whereAt i j u hu with x|x <;> rcases whereAt k l u hv with y|y
    · exact rooms.share i k ne ⟨x,y⟩
    · exact (rooms.clear k u y i x).elim
    · exact (rooms.clear i u x k y).elim
    -- A shared star center would force an original edge into two marked triples.
    obtain ⟨t,ht⟩ := y.2.2.2 _ (x.2.2.1 0).incident.1
    exact (net.separate _ (mem_univ _) _ (mem_univ _) (rooms.inj.ne ne) 0 t ht.symm).elim
  obtain ⟨H,h⟩ := contractSites G W S (e ∘ τ) f cog b sites target exterior
  exact exhibitPaint G e τ f cog b H rooms.inj (fun i j k l ↦ Ne.symm (free k l i j)) h

end GroupOptimization.GeneralDeltaIP.Mark
