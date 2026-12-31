import GeneralDeltaIP.RankError.Reindex
import GeneralDeltaIP.RankError.Results
import GeneralDeltaIP.Replication.Spectrum

/-! # Uniform distance bounds and uniform rank error bounds

Every space can be relabelled into an identity chart for its saturated
binary reduction. The relabelling preserves the rational cap as well as
the binary distance. The factor two occurs only in passing from distance
to rank error.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Replication Saturation

variable {D a : ℕ}

theorem ByRank.distance (h : ByRank D a) {ι : Type} [Fintype ι]
    (L : Submodule ℚ (ι → ℚ)) (hl : Cap.AtMost L D) : d₂ L ≤ a := by
  obtain ⟨r, s, e, A, he⟩ := RankError.reindex (modTwo L)
  have hc := (atMost_copies_iff e.surjective).mpr hl
  have hg : modTwo (copies L e) = graph A := (modTwo_copies e.surjective L).trans he
  rw [← d₂_copies e.surjective L, d₂, hg]
  exact (comparison A).1.trans (h _ A hc hg)

theorem byRank_of_distance (h : ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
    Cap.AtMost L D → d₂ L ≤ a) : ByRank D (2 * a) := by
  intro r s L A hl hg
  have hd := h L hl
  rw [d₂, hg] at hd
  exact (comparison A).2.1.trans (Nat.mul_le_mul_left 2 hd)

theorem boundedDistanceAt_iff_byRank (D : ℕ) : BoundedDistanceAt D ↔ ∃ a, ByRank D a := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨2 * a, byRank_of_distance h⟩
  · rintro ⟨a, h⟩
    exact ⟨a, h.distance⟩

theorem chartBound : ChartBound :=
  ⟨fun _ _ h => h.distance, fun _ _ h => byRank_of_distance h, boundedDistanceAt_iff_byRank⟩

end GroupOptimization.GeneralDeltaIP.RankError
