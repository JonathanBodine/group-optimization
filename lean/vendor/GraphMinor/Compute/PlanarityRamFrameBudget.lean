-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.PlanarityRamWork

/-!
# Fuel for the functional frame search

Each nonempty-frame step consumes one unit of the remaining-work measure.
Discovery transfers rather than duplicates a child's unscanned incidences.
Consequently sufficient fuel gives a successful functional search on lists
whose neighbors are in range. This is the fuel argument used in comparing
the RAM component loop with `searchFrames`.
-/

@[expose] public section
namespace GraphMinor.Compute.PlanarityRam

open LRPlanarity

/-- A frame with an unscanned entry names a valid vertex and a valid neighbor. -/
theorem scannedNeighbor_valid (adj : Array (List ℕ))
    (hadj : ∀ v : Fin adj.size, ∀ u ∈ adj[v.val]!, u < adj.size)
    (f : Frame) (hscan : f.next < adj[f.vertex]!.length) :
    adj[f.vertex]![f.next]! < adj.size := by
  have hv : f.vertex < adj.size := by
    by_contra hn
    have he : adj[f.vertex]! = [] := getElem!_neg adj f.vertex hn
    simp only [he, List.length_nil] at hscan
    omega
  have hm : adj[f.vertex]![f.next]! ∈ adj[f.vertex]! := by
    rw [getElem!_pos (adj[f.vertex]!) f.next hscan]
    exact List.getElem_mem hscan
  exact hadj ⟨f.vertex, hv⟩ _ hm

end GraphMinor.Compute.PlanarityRam
