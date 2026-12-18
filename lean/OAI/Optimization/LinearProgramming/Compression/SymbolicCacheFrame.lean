import OAI.Optimization.LinearProgramming.Compression.SymbolicQueryLayout
import OAI.Optimization.LinearProgramming.Compression.SmallProxyCacheFrame

/-! Stability of a previously computed log cache through a mixed query. The
allocator reserves disjoint caller pages for the cache, row and temporary power tapes. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open RAM RAM.Callable MinorProxyCache

theorem SymbolicQueryFrame.stableCache {m t : Memory ℚ} {L : Buffers} {n fuel prec : ℕ} {mag : ℕ → ℚ}
    (fr : SymbolicQueryFrame n fuel m t) (cache : StableCache m L n fuel prec mag)
    (space : SymbolicQueryLayout m n fuel) (res : SymbolicCacheReservation m L n fuel) :
    StableCache t L n fuel prec mag := by
  have hh (i) (low : 60 ≤ i) (hi : i < 128) (aux : i < 70 ∨ 75 < i) := fr.header space i low hi aux
  have hmag : 128 ≤ L.magBase := (le_max_left ..).trans cache.separated.magHigh
  have hgrid : 128 ≤ L.gridBase := (le_max_left ..).trans cache.separated.gridHigh
  have hscale : 128 ≤ L.scalePtr := (le_max_left ..).trans cache.separated.scaleHigh
  have hf := space.flagDim
  rw [cache.header.flags] at hf
  refine ⟨cache.header.transfer (fun i a b => hh i (by omega) (by omega) (by omega)),
    cache.separated,?_,cache.positive,?_,?_,(hh 61 (by decide) (by decide) (by decide)).trans cache.any,
    (hh 62 (by decide) (by decide) (by decide)).trans cache.zero,
    (fr.high_data _ hscale res.scale).trans cache.scale⟩
  · intro j hj
    exact (fr.high_data _ (by omega) (res.magnitudes j hj)).trans (cache.magnitude j hj)
  · intro j hj
    exact (fr.high_data _ (by omega) (res.numerators j hj)).trans (cache.numerator j hj)
  · intro j hj
    have high := cache.separated.flagHigh
    exact (fr.index _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (res.flags j hj)).trans (cache.symbolic j hj)

end Compression
end LinearProgramming
end Optimization
end OAI
