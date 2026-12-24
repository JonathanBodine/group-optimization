import TrimodularChallenges.Thin
import TrimodularIP.Sites.Thin
import TrimodularIP.Structure.Extreme

/-! # Corollary 5.6 in the original cone, with three uniform bounds -/

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Sites
open scoped Classical

theorem nearMinimizingPositions : NearMinimizingPositions := by
  refine ⟨fun M η ↦ ⌈thinBound M η⌉₊, fun M ↦ ⌈thinBound M (1/4)⌉₊,
    fun B ↦ ⌈thinBound (3 * (⌈B⌉ : ℤ)) (1/4)⌉₊, ?_⟩
  intro ι κ _ _ n D F γ Y H B h hex _ hy hH hm
  have ray {r} : PositionRay D r → PrimitiveExtremeRay D r :=
    (positionRay_iff h.rounding).mp
  have he (r) (hr : PositionRay D r) := hex r (ray hr)
  have bound {m : ℕ} {x : ℝ} (hx : (m : ℝ) < x) : m ≤ ⌈x⌉₊ := by
    exact_mod_cast hx.le.trans (Nat.le_ceil x)
  constructor
  · intro M f hf hM J hone
    have ha : AdmissibleHeight D γ f := by
      refine ⟨hf.1,fun z ↦ ?_⟩
      have := hf.2 z
      have := hH.2 z
      omega
    rw [sub_dotProduct, Int.cast_sub] at hM
    have meet (r : Fin n → ℤ) (hp : 0 < ∑ i ∈ J, (D *ᵥ r) i) :
        ∃ i ∈ J, (D *ᵥ r) i ≠ 0 := by
      by_contra! hz
      rw [sum_eq_zero hz] at hp
      exact lt_irrefl _ hp
    have hn (r) (hr : PositionRay D r) (hp : 0 < ∑ i ∈ J, (D *ᵥ r) i) :=
      hone r (ray hr) (meet r hp)
    constructor
    · intro η hη hc
      exact bound (thin h he ha hm (fun i ↦ (hy i).1) hM hη
        (fun r hr hp ↦ hc r (ray hr) (meet r hp)) hn)
    intro I hI hJ hc
    refine bound (thin_sites h he ha hm (fun i ↦ (hy i).1) hM hI hJ ?_ hn)
    intro r hr hp
    have hcost := hc r (ray hr) (meet r hp)
    exact_mod_cast (show ((H ⬝ᵥ r : ℤ) : ℝ) ≤ 4 * ((f ⬝ᵥ r : ℤ) : ℝ) by linarith)
  intro I hI d
  have hy' (i) : 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ ⌈B⌉ :=
    ⟨(hy i).1, by exact_mod_cast (hy i).2.trans (Int.le_ceil B)⟩
  refine bound (thin_lifts h he hH hm hy' hI (filter_subset _ _) d ?_)
  exact fun i hi r hr ↦ (mem_filter.mp hi).2 r (ray hr)

end GroupOptimization.TrimodularIP
