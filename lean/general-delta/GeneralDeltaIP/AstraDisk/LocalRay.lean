import GeneralDeltaIP.AstraDisk.PinStars
import GeneralDeltaIP.AstraDisk.Sight

/-! # Transfer of an end segment under a change of coordinates -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

variable {c v e : ℕ} {M : Marking c v e}
    {a b : Fin e → Fin v} {p : Fin v → Plane} {J A B : Fin e → Set Plane}
    {m d : Fin e → Plane} {o : Directions e}

structure LocalRay (S : Set XY) (x u : XY) : Prop where
  contains : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → x + t • u ∈ S
  only : ∀ᶠ y in 𝓝 x, y ∈ S → ∃ t : ℝ, 0 ≤ t ∧ y = x + t • u

lemma localRay {S : Set Plane} {x u : Plane} {H : Plane → XY} {w : XY}
    (p : PolySet S) (dir : directions S x = {u}) (h : Continuous H) (k : Injective H)
    (germ : ∀ᶠ t : ℝ in 𝓝 0, H (x + t • u) = H x + t • w) :
    LocalRay (H '' S) (H x) w := by
  obtain ⟨r,hr⟩ := p.localRadius x
  constructor
  · filter_upwards [germ,gt_mem_nhds hr.1] with t eq lt ht
    exact ⟨_,(rayPoint (dir.ge rfl) hr ht (show t < r from lt).le).1,eq⟩
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp germ
  let T := ball x (min d r)
  have c := ((p.compact.diff isOpen_ball :
    IsCompact (S \ T)).image h).isClosed
  have off : H x ∉ H '' (S \ T) := by
    rintro ⟨y,l,e⟩
    obtain rfl := k e
    exact l.2 (mem_ball_self (lt_min hd hr.1))
  filter_upwards [c.isOpen_compl.mem_nhds off] with z outside hz
  obtain ⟨y,v,rfl⟩ := hz
  have near : y ∈ T := by
    by_contra m
    exact outside ⟨_,⟨v,m⟩,rfl⟩
  obtain ⟨l,q⟩ := lt_min_iff.mp (mem_ball.mp near)
  by_cases e : y = x
  · exact ⟨0,le_rfl,by simp [e]⟩
  have m := ((hr.2 y q.le).mp v).resolve_left (fun a ↦ e a.1)
  have eq := mem_singleton_iff.mp (dir.le m)
  have a : x + ‖y - x‖ • u = y := by
    rw [← eq,show ‖y - x‖ • unitDir (y-x) = y - x from
      Schoenflies.smul_norm_dir (sub_ne_zero.mpr e)]
    abel
  refine ⟨_,norm_nonneg (y-x),?_⟩
  have j : ‖y-x‖ ∈ ball (0 : ℝ) d := by
    simpa [dist_eq_norm] using l
  exact (congrArg H a).symm.trans (sub j)

lemma reverseGerm {x u : Plane} {H : Plane → XY} {w : XY}
    (germ : ∀ᶠ t : ℝ in 𝓝 0, H (x + t • u) = H x + t • w) :
    ∀ᶠ t : ℝ in 𝓝 0, H (x + t • -u) = H x + t • -w := by
  have h : Tendsto (fun x : ℝ ↦ -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  simpa [neg_smul,smul_neg] using h.eventually germ

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
