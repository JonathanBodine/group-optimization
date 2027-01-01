import GeneralDeltaIP.AstraDisk.Domain

/-! # Gluing along a segment preserves polygonality and both endpoints -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma remainingTrace {x y : Sphere} (j : Jordan U) (p : PTrace U)
    (a : Arc x y V) (sub : V ⊆ U) : PTrace (closure (U \ V)) := by
  obtain ⟨b,un,hit⟩ := j.arcComplement a sub
  have tr : PTrace (closure (U \ V) ∪ V) := by rw [union_comm,un]; exact p
  exact tr.clip b.closed a.closed (by rw [inter_comm,hit]; simp)

open scoped OnePoint in
lemma PDomain.attach (h : PDomain U) (k : PDomain V) (ne : x ≠ y)
    (meet : shade U ∩ shade V = seg x y)
    (bd : seg x y ⊆ Disk.lip U ∩ Disk.lip V)
    (pole : ∞ ∉ closure V) :
    ∃ W, PDomain W ∧ closure W = closure U ∪ closure V ∧
      x ∈ Disk.lip W ∧ y ∈ Disk.lip W := by
  have eq : closure U ∩ closure V = OnePoint.some '' seg x y := by
    rw [← meet,image_inter OnePoint.coe_injective,shade]
    have e := (compactFinite isClosed_closure pole).2
    refine Subset.antisymm ?_
      (inter_subset_inter (image_preimage_subset _ _) (image_preimage_subset _ _))
    intro z hz
    obtain ⟨p,hp,rfl⟩ := e.ge hz.2
    exact ⟨⟨p,hz.1,rfl⟩,⟨p,hz.2,rfl⟩⟩
  have inc : OnePoint.some '' seg x y ⊆ frontier U ∩ frontier V := image_subset_iff.mpr bd
  have a := straightArm ne
  obtain ⟨b,d,j,W,w,un⟩ := glueDisks h.2.1 k.2.1 h.2.2 k.2.2 a eq inc
  have p := remainingTrace h.2.1 h.1 a (inc.trans inter_subset_left)
  have q := remainingTrace k.2.1 k.1 a (inc.trans inter_subset_right)
  refine ⟨W,PDomain.make (p.union q) j w.1,un,?_,?_⟩
  · rw [Disk.lip,w.2.1]; exact .inl b.left
  rw [Disk.lip,w.2.1]; exact .inl b.right

end GroupOptimization.GeneralDeltaIP.Astra.Disk
