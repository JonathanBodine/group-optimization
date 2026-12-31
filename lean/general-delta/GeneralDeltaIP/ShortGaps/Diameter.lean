import GeneralDeltaIP.ShortGaps.Thresholds
import GeneralDeltaIP.CutHeight.Metric

/-! # Bounding the distance between useful pins in one gap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable [Fintype I] {A : Finset V} {F : Finset (Finset V)} {R B C : ℝ}
variable {H : Type} [Fintype H] {S : H → Finset V} {w : H → ℝ}

theorem width (windows : D.Windows F h B) (gap : Gap F X Y)
    {z : V} (mem : z ∈ Y \ X) (crit : D.Critical z) (hx : x ∈ Y \ X) (hy : y ∈ Y \ X) :
    |h x - h y| ≤ B := by
  obtain ⟨s,t,hs,ht,lo,hi,span⟩ := windows z crit
  obtain ⟨zy,zx⟩ := mem_sdiff.mp mem
  have left : Y ⊆ above h s := (gap.2.2.2 _ hs).resolve_left
    fun sub ↦ zx (sub (mem_above.mpr lo))
  have right : above h t ⊆ X := (gap.2.2.2 _ ht).resolve_right
    fun sub ↦ hi.not_ge (mem_above.mp (sub zy))
  have each (v : V) (hv : v ∈ Y \ X) : s ≤ h v ∧ h v < t := by
    obtain ⟨vy,vx⟩ := mem_sdiff.mp hv
    exact ⟨mem_above.mp (left vy), lt_of_not_ge fun ge ↦ vx (right (mem_above.mpr ge))⟩
  exact abs_le.mpr (by constructor <;> linarith [each x hx, each y hy])

theorem diameter (windows : D.Windows F h B) (gap : Gap F X Y)
    (nn : ∀ i, 0 ≤ w i) (pos : 0 < C)
    (comp : ∀ x y, D.Implies x y → cutDistance S w x y ≤ 2*|h x - h y|)
    (far : ∀ x y, D.Critical x → D.Critical y → cutDistance S w x y ≤ R+C*|h x-h y|)
    (hx : D.Useful X Y x) (hy : D.Useful X Y y) :
    cutDistance S w x y ≤ 4*B + R + C*B := by
  obtain ⟨mx,a,ma,ca,ax⟩ := hx
  obtain ⟨my,b,mb,cb,by'⟩ := hy
  have small {u v} (mu : u ∈ Y \ X) (mv : v ∈ Y \ X)
      (p : D.Implies u v ∨ D.Implies v u) : cutDistance S w u v ≤ 2*B := by
    rcases p with p|p
    · exact (comp _ _ p).trans (by linarith [width windows gap ma ca mu mv])
    rw [dist_comm]
    exact (comp _ _ p).trans (by linarith [width windows gap ma ca mv mu])
  have xa := small mx ma ax.symm
  have ab := (far _ _ ca cb).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (width windows gap ma ca ma mb) pos.le) R)
  have by1 := small mb my by'
  linarith [dist_triangle (S := S) nn x a y, dist_triangle (S := S) nn a b y]

end GroupOptimization.GeneralDeltaIP.Packing.CutSystem
