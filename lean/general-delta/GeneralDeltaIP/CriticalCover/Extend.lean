import GeneralDeltaIP.CriticalCover.Net

/-!
# Extending the height estimate to every critical vertex

The additive error includes two trips to representatives and the
corresponding change in their height difference.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable {H : Type} [Fintype H] {S : H → Finset V} {w u : H → ℝ}
variable [Fintype I] {A : Finset V} {r C : ℝ}

theorem extend_height (nn : ∀ i, 0 ≤ w i) (pos : 0 < C)
    (cover : ∀ x, D.Critical x → ∃ y ∈ A, cutDistance S w x y ≤ r)
    (lip : ∀ x y, |h x - h y| ≤ cutDistance S w x y)
    (gap : ∀ x ∈ A, ∀ y ∈ A, cutDistance S w x y ≤ C * |h x - h y|)
    (hx : D.Critical x) (hy : D.Critical y) :
    cutDistance S w x y ≤ (2*r+C*(2*r)) + C*|h x - h y| := by
  obtain ⟨a,ha,xa⟩ := cover x hx
  obtain ⟨b,hb,yb⟩ := cover y hy
  have diff : |h a - h b| ≤ 2*r + |h x - h y| := by
    have p := abs_le.mp ((lip x a).trans xa)
    have q := abs_le.mp ((lip y b).trans yb)
    have u := abs_le.mp (le_refl |h x - h y|)
    exact abs_le.mpr (by constructor <;> linarith)
  have ab := (gap a ha b hb).trans (mul_le_mul_of_nonneg_left diff pos.le)
  have by' : cutDistance S w b y ≤ r := by rw [dist_comm]; exact yb
  linarith [dist_triangle (S := S) nn x a y, dist_triangle (S := S) nn a b y]

end GroupOptimization.GeneralDeltaIP.Packing.CutSystem
