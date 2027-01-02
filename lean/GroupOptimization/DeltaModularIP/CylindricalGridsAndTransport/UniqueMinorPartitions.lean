import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Border.Pivot
import Mathlib.Analysis.Convex.GaugeRescale

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

/-- Corollary 9.2 (Unique minor partitions). If exactly one choice of contracted
elements gives the prescribed labelled minor, a linear order has every prefix
of connectivity at most w(h)+2h. V represents the binary matroid in rows. -/
theorem uniqueMinorPartitions (h w : ℕ) (_hh : 1 ≤ h) (hw : BorderedBound h w)
    [Fintype E] (V : BinarySpace E) (S : Set E) (hs : S.ncard ≤ h)
    (M' : Matroid S) (_hground : M'.E = Set.univ) (hu : ∃! C, givesMinor V S M' C) :
    ∃ e : E ≃ Fin (Fintype.card E), ∀ k : ℕ,
      let X := {i | (e i).val < k}
      finrank (ZMod 2) (proj V X) + finrank (ZMod 2) (proj V Xᶜ) - finrank (ZMod 2) V ≤
        w+2*h := by
  obtain ⟨C, ⟨sub, ranks⟩, unique⟩ := hu
  have one : Shared.Strip.uniqueOn V S Sᶜ C := by
    refine ⟨sub, ?_⟩
    intro D hd eq
    change proj (pins V D) S = proj (pins V C) S at eq
    apply unique
    exact ⟨hd, fun X ↦ by rw [eq]; exact ranks X⟩
  obtain ⟨B, v, frame⟩ := Shared.Border.findFrame V S C one
  have side : Fintype.card S ≤ h := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hs
  have other : Fintype.card B ≤ h := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      (Set.ncard_le_ncard frame.terminals).trans hs
  let A := Shared.Border.present S C B v
  have bound : Shared.Binary.linearWidth (Shared.Border.normalized A) ≤ w :=
    hw (Matrix.of A.entry) (Matrix.of A.out) (Matrix.of A.feed).transpose side other
      (Shared.Border.presentValid V S C B v one frame)
  have width := (Shared.Border.chartWidth V S C B v frame).trans
    (Nat.add_le_add bound (Nat.mul_le_mul_left 2 hs))
  obtain ⟨e, he⟩ := Shared.Binary.linearAtMost_linearWidth V
  exact ⟨e, fun k ↦ (he k).trans width⟩

end GroupOptimization.DeltaModularIP.Disk
end
