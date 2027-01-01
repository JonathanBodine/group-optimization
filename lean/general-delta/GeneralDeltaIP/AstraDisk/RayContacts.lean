import GeneralDeltaIP.AstraDisk.PixelBounds
import GeneralDeltaIP.AstraDisk.Scene

/-! # The end of a fine enough digitized ray is pendant -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}

lemma LocalRay.contact (d : LocalRay A x (delta i)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (n : ℕ) (r : ℝ) (p : Vertex n) (Y : Set (Vertex n)),
      view r h p = x → core p → (∀ q, bridge {q} {p} → q ∉ Y) →
        pendant (pixels n r h A) Y p i := by
  obtain ⟨ε,pos,near⟩ := Metric.mem_nhds_iff.mp d.only
  filter_upwards [d.contains.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos pos))] with h inA hh lt n r p Y eq k off
  change 0 < h at hh
  change h < ε / 2 at lt
  obtain ⟨q,s,b⟩ := advance i k
  have m : view r h q ∈ A := by rw [s.move,eq]; exact inA hh
  refine ⟨q,⟨⟨_,m,mem_closedBall_self (half_pos hh).le⟩,off _ b⟩,b,s.less,?_⟩
  rintro z ⟨y,hy,l⟩ t
  have small : y ∈ ball x ε := by
    rw [mem_ball,← eq]
    linarith [mem_closedBall.mp l,t.dist (r:=r) hh,dist_triangle y (view r h z) (view r h p)]
  obtain ⟨u,h,rfl⟩ := near small hy
  rw [← eq] at l
  exact (ray_step hh t h l).unique s

lemma closedTest (ha : IsClosed A) (x : XY) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (n : ℕ) (r : ℝ) (p : Vertex n),
      view r h p = x → (p ∈ pixels n r h A ↔ x ∈ A) := by
  by_cases v : x ∈ A
  · filter_upwards [self_mem_nhdsWithin] with h hh n r p eq
    exact iff_of_true ⟨_,v,by rw [eq]; exact mem_closedBall_self (half_pos (show 0 < h from hh)).le⟩ v
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (ha.isOpen_compl.mem_nhds v)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)]
    with h hh l n r p eq
  refine iff_of_false ?_ v
  rintro ⟨y,hy,b⟩
  rw [eq,mem_closedBall] at b
  exact sub (mem_ball.mpr (by linarith [show h < ε from l])) hy

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
