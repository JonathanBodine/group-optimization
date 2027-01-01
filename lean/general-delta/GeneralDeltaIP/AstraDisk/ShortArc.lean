import GeneralDeltaIP.AstraDisk.ReachExtra

/-! # Drawing a path across two intersecting polygonal sets -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {x y a b c d : Sphere} {P Q R S T U V W A B C D L M : Set Sphere}

lemma PTrace.closed (p : PTrace A) : IsClosed A := by
  obtain ⟨S,h,rfl⟩ := p
  exact PolySet.closed ⟨S,h,rfl⟩

lemma Jordan.closed (q : Jordan Q) : IsClosed Q := by
  obtain ⟨U,V,s⟩ := q.partition
  rw [← q.frontier s.region]
  exact isClosed_frontier

lemma PTrace.path (p : PTrace A) (c : IsPreconnected A) (hx : x ∈ A) (hy : y ∈ A)
    (ne : x ≠ y) : ∃ D ⊆ A, Arc x y D := by
  obtain ⟨u,rfl⟩ := p.plane hx
  obtain ⟨v,rfl⟩ := p.plane hy
  obtain ⟨S,h,rfl⟩ := p
  have p' : PolySet (carrier S) := ⟨S,h,rfl⟩
  have a : IsConnected (OnePoint.some '' carrier S) := ⟨⟨_,hx⟩,c⟩
  have con := a.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap (image_subset_range _ _)
  rw [preimage_image_eq _ OnePoint.coe_injective] at con
  obtain ⟨T,sub,B,path⟩ := p'.into con.2 (OnePoint.coe_injective.mem_set_image.mp hx)
    (OnePoint.coe_injective.mem_set_image.mp hy)
  obtain ⟨D,ds,F,_,s⟩ := simplifyPaths _ _ _ _ path (fun e ↦ ne (congrArg OnePoint.some e))
  exact ⟨_,image_mono (ds.trans sub),s.2.1.lift⟩

lemma Arc.until (r : Arc x y A) (cl : IsClosed B) (hy : y ∈ B) (hx : x ∉ B) :
    ∃ z ∈ B, ∃ D ⊆ A, Arc x z D ∧ D ∩ B ⊆ {z} := by
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := r
  obtain ⟨u,m,l⟩ := (cl.preimage hf).isCompact.exists_isLeast ⟨1,hy⟩
  have ne : u ≠ 0 := fun e ↦ hx (e ▸ m)
  refine ⟨_,m,_,image_subset_range _ _,Arc.prefix hf hi ne,?_⟩
  rintro _ ⟨⟨v,n,rfl⟩,w⟩
  exact congrArg f (le_antisymm n (l w))

lemma shortArc (l : PTrace L) (r : PTrace R) (c : IsConnected L) (d : IsConnected R)
    (hit : (L ∩ R).Nonempty) (cl : IsClosed Q) (off : Disjoint Q (L ∩ R))
    (nl : (Q ∩ L).Nonempty) (nr : (Q ∩ R).Nonempty) :
    ∃ a ∈ Q ∩ L, ∃ b ∈ Q ∩ R, ∃ A ⊆ L ∪ R, Arc a b A ∧ A \ {a,b} ⊆ Qᶜ ∧
      ((A \ {a,b}) ∩ (L ∩ R)).Nonempty := by
  obtain ⟨x,u,v⟩ := nl
  obtain ⟨y,w,z⟩ := nr
  have no : x ∉ Q ∩ R := fun m ↦ Set.disjoint_left.mp off u ⟨v,m.2⟩
  obtain ⟨A,s,p⟩ := (l.union r).path (c.union hit d).2 (.inl v) (.inr z)
    (fun e ↦ no (e.symm ▸ (show y ∈ Q ∩ R from ⟨w,z⟩)))
  obtain ⟨b,hb,D,t,arc,k⟩ := p.until (cl.inter r.closed) ⟨w,z⟩ no
  have nb : b ∉ Q ∩ L := fun m ↦ Set.disjoint_left.mp off hb.1 ⟨m.2,hb.2⟩
  obtain ⟨a,ha,E,i,g,j⟩ := arc.reverse.until (cl.inter l.closed) ⟨u,v⟩ nb
  have sub := i.trans (t.trans s)
  refine ⟨a,ha,b,hb,E,sub,g.reverse,?_,?_⟩
  · rintro m ⟨h,n⟩ q
    rcases sub h with a|a
    · exact n (.inl (j ⟨h,q,a⟩))
    exact n (.inr (k ⟨i h,q,a⟩))
  obtain ⟨m,n,q⟩ := isPreconnected_closed_iff.mp g.connected.2 L R l.closed r.closed sub
    ⟨a,g.right,ha.2⟩ ⟨b,g.left,hb.2⟩
  refine ⟨m,⟨n,?_⟩,q⟩
  rintro (e|e)
  · exact Set.disjoint_left.mp off ha.1 (e ▸ q)
  exact Set.disjoint_left.mp off hb.1 ((mem_singleton_iff.mp e) ▸ q)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
