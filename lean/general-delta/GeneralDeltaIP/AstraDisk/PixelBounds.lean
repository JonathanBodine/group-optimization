import GeneralDeltaIP.AstraDisk.PixelSteps

/-! # Coordinate and distance estimates for points in neighboring pixels -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}

def axis (b : Bool) (z : XY) : ℝ := if b then z.2 else z.1

lemma dist_iff_axis :
    dist x y ≤ r ↔ ∀ b, |axis b x - axis b y| ≤ r := by
  rw [← mem_closedBall,inSquare]
  constructor
  · rintro ⟨l,k⟩ (_|_)
    · exact l
    exact k
  exact fun t ↦ ⟨t false,t true⟩

lemma view_axis (b : Bool) :
    axis b (Clusters.view r h p) = coord b p * h - r := by
  cases b <;> rfl

lemma axis.gap (pos : 0 < h) {b : Bool} (l : coord b p < coord b q) :
    axis b (view r h p) + h ≤ axis b (view r h q) := by
  rw [view_axis,view_axis]
  have k : (coord b p:ℝ) + 1 ≤ coord b q := by exact_mod_cast l
  linarith [mul_le_mul_of_nonneg_right k pos.le]

lemma view.unique (pos : 0 < h) (b : dist (view r h p) (view r h q) < h) : p = q := by
  apply coord_ext
  intro i
  obtain ⟨a,t⟩ := abs_le.mp ((dist_iff_axis (x := view r h p) (y := view r h q)).mp le_rfl i)
  rcases lt_trichotomy (coord i p) (coord i q) with l|l|l
  · linarith [axis.gap (r:=r) pos l]
  · exact l
  linarith [axis.gap (r:=r) pos l]

lemma bridge.dist (b : bridge {q} {p}) (pos : 0 < h) :
    dist (view r h q) (view r h p) ≤ h := by
  rw [dist_iff_axis]
  intro i
  rw [view_axis,view_axis,abs_le]
  obtain ⟨l,k⟩ := b.close i
  have a : (coord i q:ℝ) ≤ coord i p + 1 := by exact_mod_cast l
  have d : (coord i p:ℝ) ≤ coord i q + 1 := by exact_mod_cast k
  constructor <;> linarith [mul_le_mul_of_nonneg_right a pos.le,mul_le_mul_of_nonneg_right d pos.le]

lemma ray_step (pos : 0 < h) (b : bridge {q} {p}) {t : ℝ} (ht : 0 ≤ t)
    (l : view r h p + t • delta i ∈ closedBall (view r h q) (h/2)) : step i p q := by
  have a : axis (!i.1) (view r h p + t • delta i) = axis (!i.1) (view r h p) := by
    rcases i with ⟨_|_,_|_⟩ <;> simp [axis,delta]
  have e : coord (!i.1) p = coord (!i.1) q := by
    have m := dist_iff_axis.mp (mem_closedBall.mp l) (!i.1)
    rw [a,abs_le] at m
    rcases lt_trichotomy (coord (!i.1) p) (coord (!i.1) q) with k|k|k
    · linarith [axis.gap (r:=r) pos k]
    · exact k
    linarith [axis.gap (r:=r) pos k]
  have ne : coord i.1 p ≠ coord i.1 q := by
    intro m
    apply b.ne.symm
    rcases i with ⟨_|_,s⟩
    · exact Prod.ext (Fin.ext m) (Fin.ext e)
    exact Prod.ext (Fin.ext e) (Fin.ext m)
  have eq : axis i.1 (view r h p + t • delta i) =
      axis i.1 (view r h p) + (if i.2 then -t else t) := by
    rcases i with ⟨_|_,_|_⟩ <;> simp [axis,delta]
  have m := dist_iff_axis.mp (mem_closedBall.mp l) i.1
  rw [eq,abs_le] at m
  refine ⟨e,?_⟩
  have d := b.close i.1
  by_cases c : i.2 = true <;> simp [c] at m ⊢
  · by_contra z
    linarith [axis.gap (r:=r) pos (show coord i.1 p < coord i.1 q from by omega)]
  by_contra z
  linarith [axis.gap (r:=r) pos (show coord i.1 q < coord i.1 p from by omega)]

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
