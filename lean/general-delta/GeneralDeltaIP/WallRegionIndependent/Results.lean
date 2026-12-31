import GeneralDeltaChallenges.WallRegionTest
import GeneralDeltaIP.WallRegionLocal.Results
import GeneralDeltaIP.WallRegionFactor.Results
import GeneralDeltaIP.WallRegionWords.Results
import GeneralDeltaIP.WallRegionRank.Results

/-! # Independent tests from separated physical factors -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Tracks
open scoped Classical

private theorem evaluate {a m t : ℕ} {P : Panel a m t} (S : Set P.Labels)
    {h : P.F} {z : Bits (P.F ⊕ Tracks.Mark P.D)} (loc : Local P.q h z)
    (x y : Bits (P.F ⊕ Tracks.Mark P.D)) (eq : ∀ i, P.q i = h → y (.inl i) = x (.inl i)) :
    P.test S z (P.output y) =
      phys P.F (Tracks.Mark P.D) z ⬝ᵥ (P.physical S).indicator (phys P.F (Tracks.Mark P.D) x) := by
  change _ ⬝ᵥ P.coordinates (S.indicator (P.output y)) = _
  rw [physicalValues]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P.q i = h
  · have same : phys _ _ y i = phys _ _ x i := eq i hi
    by_cases mem : i ∈ P.physical S <;> simp [mem,same]
  have off : phys _ _ z i = 0 := loc i hi
  rw [off,zero_mul,zero_mul]

theorem independent : Independent := by
  intro J _ a m t P S i v inside ne hit sep
  choose z hz localZ x hx off val using fun j ↦
    factor P.T P.q (P.physical S) (i j) (v j) P.faithful P.parts P.connected (inside j) (hit j)
  refine ⟨z,fun j ↦ ⟨hz j,localZ j⟩,signals _ _ ?_⟩
  intro j
  obtain ⟨y,hy,same,zero⟩ := isolate P.T P.q (P.q (i j)) (v j) (x j)
    P.faithful P.parts (hx j) (off j)
  have mem : P.output y ∈ P.R := (grounded a m t P).2.le ⟨y,hy,rfl⟩
  refine ⟨P.output y,mem,(evaluate S (localZ j) (x j) y same).trans (val j),?_⟩
  intro k nk
  have miss : ¬ TableRegion.meets P.T P.q (P.q (i k)) (v j) := by
    intro meet
    exact sep k j nk ((locality a m t P _ (physical_used (inside k)) _ (ne k) (hit k)).2
      _ (ne j) meet)
  have vanish (e : P.F) (he : P.q e = P.q (i k)) : y (.inl e) = 0 := by
    apply zero e
    · intro eq
      exact miss ((eq.symm.trans he) ▸ hit j)
    rwa [he]
  change P.test S (z k) (P.output y) = 0
  rw [evaluate S (localZ k) 0 y vanish,map_zero,Device.Words.dot,dotProduct_zero]

end GroupOptimization.GeneralDeltaIP.WallRegion
