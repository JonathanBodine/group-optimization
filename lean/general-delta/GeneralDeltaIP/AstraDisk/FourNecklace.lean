import GeneralDeltaIP.AstraDisk.Opposite

/-! # Reading the ordered corner pairs of a four-edge rim -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric
open scoped Classical OnePoint

namespace Village

variable {x y z w : Sphere} {A B C D U W : Set Sphere} {p q : Plane} {r : ℝ}
variable {p : Fin 4 → Sphere}

variable {K : Fin 4 → Set Sphere}

lemma consecutive (h : Book.Necklace p K C) {i j k : Fin 4}
    (u : finRotate _ i = j) (v : finRotate _ j = k) (ne : i ≠ j) (d : i ≠ k) :
    Arc (p i) (p k) (K i ∪ K j) := by
  have a := h.arc i
  have b := h.arc j
  rw [u] at a
  rw [v] at b
  refine a.concatenate b ?_ ?_
  · intro z l r
    obtain ⟨w,rfl⟩ := h.meet _ _ ne ⟨l,r⟩
    have g := h.touch i w l
    have f := h.touch j w r
    rw [u] at g
    rw [v] at f
    exact congrArg p (g.elim (fun e ↦ f.resolve_right (fun z ↦ d (e.symm.trans z))) id)
  obtain ⟨x,m⟩ := h.omitPoint
  exact ⟨x,fun l ↦ m (union_subset (h.sub _) (h.sub _) l)⟩

lemma oppositeMeet (h : Book.Necklace p K C) {z} {i j : Fin 4}
    (a : i = 0 ∨ i = 1) (b : j = 2 ∨ j = 3)
    (l : z ∈ K i) (r : z ∈ K j) : z ∈ ({p 0,p 2} : Set Sphere) := by
  obtain ⟨w,rfl⟩ := h.meet i j (by omega) ⟨l,r⟩
  have m : ∀ i j w : Fin 4, i = 0 ∨ i = 1 → j = 2 ∨ j = 3 →
      w = i ∨ w = finRotate _ i → w = j ∨ w = finRotate _ j → w = 0 ∨ w = 2 := by decide
  exact (m i j w a b (h.touch i w l) (h.touch j w r)).imp (congrArg _) (congrArg _)

lemma four_order (h : Book.Necklace p K C) : Four C p := by
  have l := consecutive h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (by decide)
  have r := consecutive h (i := 2) (j := 3) (k := 0) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h.points,_,_,l,r.reverse,?_,?_,.inr (h.arc 1).left,.inr (h.arc 3).left⟩
  · rw [h.all]
    ext z
    simp [Fin.exists_fin_succ,or_assoc]
  refine Subset.antisymm ?_ (insert_subset ⟨l.left,r.right⟩
    (singleton_subset_iff.mpr ⟨l.right,r.left⟩))
  rintro z ⟨a|a,b|b⟩ <;> exact oppositeMeet h (l := a) (r := b) (by decide) (by decide)

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
