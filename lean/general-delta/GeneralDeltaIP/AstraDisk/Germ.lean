import GeneralDeltaIP.AstraDisk.Incident

/-! # Both adjacent sectors meet every point on a radius in their closures -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma nearRadius (hd : ‖d‖ = 1) (ht : 0 < t) (lt : t < r) {a b p : Plane}
    {ε : ℝ} (he : 0 < ε) (cond : ∀ s : ℝ, 0 < s → s < ε → t • d + s • p ∈ ccw a b) :
    x + t • d ∈ closure (wedge x a b r) := by
  rw [_root_.mem_closure_iff]
  intro N hN hx
  let f := fun s : ℝ ↦ x + (t • d + s • p)
  have cont : Continuous f := by unfold f; fun_prop
  have mem : f 0 ∈ ball x r ∩ N := by
    simp only [f,zero_smul,add_zero,mem_inter_iff,mem_ball,radialPoint hd ht]
    exact ⟨lt,hx⟩
  obtain ⟨δ,hδ,sub⟩ := Metric.isOpen_iff.mp ((isOpen_ball.inter hN).preimage cont) 0 mem
  obtain ⟨s,hs,h⟩ := exists_between (lt_min hδ he)
  have m : f s ∈ ball x r ∩ N := sub (mem_ball.mpr (by
    rw [dist_zero_right,Real.norm_of_nonneg hs.le]
    exact (lt_min_iff.mp h).1))
  refine ⟨_,m.2,?_,m.1⟩
  simpa [f] using cond s hs (lt_min_iff.mp h).2

open Schoenflies.Plane in
lemma radiusTouches (hd : ‖d‖ = 1) (hw : ‖w‖ = 1) (ne : d ≠ w) (ht : 0 < t) (lt : t < r) :
    x + t • d ∈ closure (wedge x d w r) ∧ x + t • d ∈ closure (wedge x w d r) := by
  rcases lt_trichotomy 0 (det d w) with pos|eq|neg
  · obtain ⟨ε,he,h⟩ := exists_germ_threshold pos
    refine ⟨nearRadius (p := perp d) hd ht lt (mul_pos he ht)
      (fun s hs l ↦ (h _ _ ht hs l).2.1), nearRadius (p := -perp d) hd ht lt
        (mul_pos he ht) (fun s hs l ↦ ?_)⟩
    rw [smul_neg,← sub_eq_add_neg]
    exact (h _ _ ht hs l).1.1
  · obtain rfl := eq_neg_of_det_eq_zero hd hw ne eq.symm
    refine ⟨nearRadius (p := perp d) hd ht lt one_pos (fun s hs _ ↦ ?_),
      nearRadius (p := -perp d) hd ht lt one_pos (fun s hs _ ↦ ?_)⟩
    · change _ ∈ arcCCW _ _
      rw [arcCCW_neg]
      simpa [det_germ_self,hd]
    · have e : arcCCW (-d) d = {v | 0 < det (-d) v} := by simpa using arcCCW_neg (-d)
      change _ ∈ arcCCW _ _
      rw [e,smul_neg,← neg_smul]
      have aux : ∀ u : Plane, det (-d) u = -det d u := fun u ↦ by simp [det]; ring
      simp only [mem_ofPred_eq,aux,det_germ_self,hd]
      simpa
  rw [det_comm,neg_lt_zero] at neg
  obtain ⟨ε,he,h⟩ := exists_germ_threshold neg
  refine ⟨nearRadius (p := perp d) hd ht lt (mul_pos he ht)
      (fun s hs l ↦ (h _ _ ht hs l).1.2), nearRadius (p := -perp d) hd ht lt
        (mul_pos he ht) (fun s hs l ↦ ?_)⟩
  rw [smul_neg,← sub_eq_add_neg]
  exact (h _ _ ht hs l).2.2

end GroupOptimization.GeneralDeltaIP.Astra.Disk
