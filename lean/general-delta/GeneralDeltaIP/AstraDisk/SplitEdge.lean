import GeneralDeltaIP.AstraDisk.Surgery

/-! # The two halves of a drawn edge -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E I : Type} {a b m : E → Plane} {J K : E × Bool → Set Plane}
    {H B F : Set E} {e f : E} {W : Set Plane} {S : I → Set E} {N : Set Sphere}

lemma graphTrace.inc (m : e ∈ F) : edgeTrace J e ⊆ graphTrace J F :=
  subset_biUnion_of_mem m

lemma graphTrace.mem {z : Plane} : z ∈ graphTrace J F ↔ ∃ i : E × Bool, i.1 ∈ F ∧ z ∈ J i := by
  constructor
  · intro m
    obtain ⟨i,n,k⟩ := mem_iUnion₂.mp m
    rcases k with k|k
    · exact ⟨(i,false),n,k⟩
    exact ⟨(i,true),n,k⟩
  rintro ⟨⟨i,t⟩,n,k⟩
  apply graphTrace.inc (e := i) n
  cases t
  · exact .inl k
  exact .inr k

lemma graphTrace.mono (sub : B ⊆ F) : graphTrace J B ⊆ graphTrace J F :=
  fun _ w ↦ by
    obtain ⟨i,n,k⟩ := graphTrace.mem.mp w
    exact graphTrace.mem.mpr ⟨i,sub n,k⟩

namespace SplitGraph
variable (g : SplitGraph a b m J H W)
include g

lemma left (h : e ∈ H) : a e ∈ W := g.ends (e,false) h

lemma right (h : e ∈ H) : b e ∈ W := g.ends (e,true) h

lemma mark (h : e ∈ H) : m e ∈ edgeTrace J e :=
  .inl (Arm.right (g.drawn (e,false) h).2)

lemma atMark (h : e ∈ H) (i : E × Bool) (k : i.1 ∈ H) (w : m e ∈ J i) : e = i.1 := by
  rcases (g.vertex i k).le ⟨w,.inr ⟨e,h,rfl⟩⟩ with eq|eq
  · exact (g.fresh e h (eq.symm ▸ g.ends i k)).elim
  exact g.marks h k eq

lemma contacts (h : e ∈ H) {z : Plane} (u : z ∈ edgeTrace J e) (w : z ∈ W ∪ m '' H) :
    z ∈ ({a e,b e,m e} : Set Plane) := by
  rcases u with u|u
  · rcases (g.vertex (e,false) h).le ⟨u,w⟩ with q|q
    · exact .inl q
    exact .inr (.inr q)
  exact .inr ((g.vertex (e,true) h).le ⟨u,w⟩)

lemma crossed (h : e ∈ H) (i : E × Bool) (k : i.1 ∈ H \ {e}) :
    edgeTrace J e ∩ J i ⊆ W := by
  rintro z ⟨u,w⟩
  have hit : z ∈ W ∪ m '' H := by
    rcases u with u|u
    · exact g.meet (e,false) i h k.1 (fun eq ↦ k.2 (congrArg Prod.fst eq.symm)) ⟨u,w⟩
    exact g.meet (e,true) i h k.1 (fun eq ↦ k.2 (congrArg Prod.fst eq.symm)) ⟨u,w⟩
  rcases g.contacts h u hit with n|n|n
  · exact n.symm ▸ g.left h
  · exact n.symm ▸ g.right h
  exact (k.2 (g.atMark h i k.1 ((mem_singleton_iff.mp n) ▸ w)).symm).elim

lemma path (h : e ∈ H) (ne : a e ≠ b e) : Arm (a e) (b e) (edgeTrace J e) := by
  have l := g.drawn (e,false) h
  have r := g.drawn (e,true) h
  rw [Arm,edgeTrace,image_union]
  apply Arc.concatenate l.2 r.2.reverse _ (PTrace.union l.1 r.1).omit
  rintro _ ⟨z,k,rfl⟩ w
  have p := OnePoint.coe_injective.mem_set_image.mp w
  have q := g.meet (e,false) (e,true) h h (by simp) ⟨k,p⟩
  rcases (g.vertex (e,false) h).le ⟨k,q⟩ with n|n
  · rcases (g.vertex (e,true) h).le ⟨p,q⟩ with d|d
    · exact (ne ((show z = a e from n).symm.trans d)).elim
    exact congrArg OnePoint.some (show z = m e from d)
  exact congrArg OnePoint.some (show z = m e from n)

lemma nonloop (h : e ∈ B) (sub : B ⊆ H) (other : (B \ {e}).Nonempty)
    (j : Jordan (OnePoint.some '' graphTrace J B)) : a e ≠ b e := by
  intro eq
  have he := sub h
  have l : Arm (a e) (m e) (J (e,false)) := (g.drawn (e,false) he).2
  have r : Arm (a e) (m e) (J (e,true)) := by rw [eq]; exact (g.drawn (e,true) he).2
  obtain ⟨c,un,_⟩ := j.arcComplement l
    (image_mono (subset_union_left.trans (graphTrace.inc h)))
  have sub' : OnePoint.some '' J (e,true) ⊆ closure
      (OnePoint.some '' graphTrace J B \ OnePoint.some '' J (e,false)) := by
    rw [← r.remove.2]
    apply closure_mono
    rintro _ ⟨⟨z,w,rfl⟩,no⟩
    refine ⟨⟨z,graphTrace.inc h (.inr w),rfl⟩,fun u ↦ no ?_⟩
    have p := OnePoint.coe_injective.mem_set_image.mp u
    have q := g.meet (e,false) (e,true) he he (by simp) ⟨p,w⟩
    rcases (g.vertex (e,false) he).le ⟨p,q⟩ with n|n
    · exact .inl (congrArg OnePoint.some (show z = a e from n))
    exact .inr (congrArg OnePoint.some (show z = m e from n))
  rw [← r.eq_of_subset c sub',← image_union] at un
  obtain ⟨f,hf,n⟩ := other
  have k := (OnePoint.coe_injective.image_injective un).ge (graphTrace.inc hf (g.mark (sub hf)))
  rcases k with k|k
  · exact n (g.atMark (sub hf) (e,false) he k)
  exact n (g.atMark (sub hf) (e,true) he k)

end SplitGraph

end GroupOptimization.GeneralDeltaIP.Astra.Disk
