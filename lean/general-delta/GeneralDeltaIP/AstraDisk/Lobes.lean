import GeneralDeltaIP.AstraDisk.Thicken

/-! # Two subdisks along a polygonal crosscut -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

structure Lobes (U V W A : Set Sphere) : Prop where
  left : PDomain V
  right : PDomain W
  split : Splits (U \ A) V W
  boundary : frontier V ∪ frontier W = A ∪ frontier U
  meet : frontier V ∩ frontier W = A
  closureEq : closure V ∪ closure W = closure U

lemma PDomain.split (p : PDomain U) (hx : x ∈ frontier U) (hy : y ∈ frontier U) (ne : x ≠ y)
    (a : Arc x y A) (tr : PTrace A) (sub : A \ {x,y} ⊆ U) : ∃ V W, Lobes U V W A ∧
      x ∈ frontier V ∧ y ∈ frontier V ∧ x ∈ frontier W ∧ y ∈ frontier W := by
  obtain ⟨B,D,b,d,un,eq⟩ := p.2.1.twoArcs hx hy ne
  have poly : PTrace (B ∪ D) := by rw [un]; exact p.1
  have side : Region (B ∪ D)ᶜ U := by rw [un]; exact p.2.2
  obtain ⟨V,W,k⟩ := CutData.make poly tr a b d eq side sub
  have v := k.bj.frontier k.br
  have w := k.dj.frontier k.dr
  refine ⟨V,W,⟨PDomain.make k.bpoly k.bj k.br,PDomain.make k.dpoly k.dj k.dr,k.split,
    ?_,?_,k.closed⟩,v.ge (.inl a.left),v.ge (.inl a.right),w.ge (.inl a.left),w.ge (.inl a.right)⟩
  · rw [v,w,← un]
    ext z
    simp only [mem_union]
    tauto
  rw [v,w,← union_inter_distrib_left,eq,union_eq_self_of_subset_right a.ends]

lemma Lobes.disjoint (h : Lobes U V W A) : Disjoint (closure V) W :=
  Set.disjoint_left.mpr fun _ m n ↦ (Set.disjoint_right.mp
    (h.split.apart.closure_left h.split.2.1) n) m

lemma Lobes.subLeft (h : Lobes U V W A) : V ⊆ U :=
  h.split.region.2.1.trans sdiff_subset

lemma Lobes.subRight (h : Lobes U V W A) : W ⊆ U :=
  h.split.symm.region.2.1.trans sdiff_subset

end GroupOptimization.GeneralDeltaIP.Astra.Disk
