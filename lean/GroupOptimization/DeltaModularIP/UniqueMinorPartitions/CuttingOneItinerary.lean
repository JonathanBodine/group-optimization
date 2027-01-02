import GroupOptimization.DeltaModularIP.Shared.Packet.Select
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.34, Claim 1 (Cutting one itinerary). Assume the finite bordered chart,
(∗) and the uncrossed strands of the proof. Boundedly many gaps hit the hulls of
all packets of 3ℓ + 2 parallel returns on a given length ℓ = d + 1 itinerary.
The number of current strands bounds ℓ. -/
theorem cuttingOneItinerary (h n m d : ℕ) (_hh : 1 ≤ h) (_hn : 3 ≤ n) (_hm : 1 ≤ m) :
    ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
      [Fintype K] {N : ℕ} (B : ChartData R C S T) (L : Strands B.A K N) (τ : Fin (d + 2) → K),
      BorderedChart h B → ShortJumps B n m → Uncrossed L → Itinerary τ →
      ∃ H : Set (Fin (N + 1)), H.ncard ≤ r ∧ (∀ g ∈ H, L.IsGap (τ 0) g) ∧ HitsHulls L τ H := by
  obtain ⟨r, cut⟩ := Shared.Packet.barrier h d
  refine ⟨r, ?_⟩
  intro R C S T K _ _ _ _ _ N B L τ good _ uncrossed itinerary
  obtain ⟨H, size, hits⟩ := cut (asPlan B L) τ (validChart B good.2.2) good.1 good.2.1
    uncrossed.1 uncrossed.2 itinerary.2
  -- Round each threshold up to the next actual gap, discarding thresholds beyond the last.
  let gaps (g : Fin (N + 1)) := {u | g ≤ u ∧ L.IsGap (τ 0) u}
  let D := {g ∈ H | (gaps g).Nonempty}
  choose! f inside least using fun g (hg : g ∈ D) ↦
    Set.exists_min_image (gaps g) id (Set.toFinite _) hg.2
  refine ⟨f '' D, le_trans (Set.ncard_image_le (Set.toFinite _))
    ((Set.ncard_le_ncard (show D ⊆ H from fun _ hx ↦ hx.1)).trans size), ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact (inside g hg).2
  intro t c par many
  obtain ⟨b, fam⟩ := parallelFamily B L τ c par
  obtain ⟨g, hg, ⟨i, lo⟩, ⟨j, hi⟩⟩ := hits c b fam many
  have ends : L.IsGap (τ 0) (max (returnEnds L τ (c j)).1 (returnEnds L τ (c j)).2) := by
    have left := (par.1 0 j).1
    have right := (par.1 (Fin.last d) j).2
    rcases max_choice (returnEnds L τ (c j)).1 (returnEnds L τ (c j)).2 with e | e
    · rw [e]
      exact ⟨uncrossed.1 _ _ left, left.2⟩
    · rw [e, itinerary.2.1]
      exact ⟨uncrossed.1 _ _ right, right.2⟩
  have mem : g ∈ D := ⟨hg, _, hi, ends⟩
  exact ⟨f g, ⟨g, mem, rfl⟩, ⟨i, lo.trans (inside g mem).1⟩, ⟨j, least g mem _ ⟨hi, ends⟩⟩⟩

end GroupOptimization.DeltaModularIP
end
