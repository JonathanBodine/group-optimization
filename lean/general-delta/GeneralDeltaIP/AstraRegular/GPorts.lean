import GeneralDeltaIP.AstraRegular.GSolid

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

variable {N : Net Γ V} {D B W : Set V}

/-- A path-closed set containing two vertices of a block contains the block.
From an outside vertex, follow a path to the first entry point, then find
a path avoiding that point. Splicing gives a forbidden excursion. -/
theorem Solid.inside (h : Solid N D B) (clos : Closed N D W)
    (overlap : (B ∩ W).Nontrivial) : B ⊆ W := by
  obtain ⟨a,⟨ab,aw⟩,b,⟨bb,bw⟩,ne⟩ := overlap
  intro x hx
  by_contra out
  obtain ⟨_,S,s,path⟩ := h.join hx ab
  obtain ⟨z,zw,d,L,p,l,only,_⟩ :=
    Trip.first path rfl (show ¬ Disjoint S W from fun dis ↦ Set.disjoint_left.mp dis path.right aw)
  have ex : ∃ y ∈ B \ {z}, y ∈ W := by
    by_cases e : a = z
    · exact ⟨b,⟨bb,fun eq ↦ ne (e.trans (show b = z from eq).symm)⟩,bw⟩
    exact ⟨a,⟨ab,e⟩,aw⟩
  obtain ⟨y,hy,yw⟩ := ex
  obtain ⟨_,T,t,q⟩ := h.reach {z} (by simp) x ⟨hx,fun e ↦ out ((show x = z from e).symm ▸ zw)⟩ y hy
  obtain ⟨u,ut,e,A,r,inc,meet,_⟩ :=
    Trip.first (Path.reverse p) rfl (show ¬ Disjoint L T from fun dis ↦
      Set.disjoint_left.mp dis p.left q.left)
  obtain ⟨_,_,_,U,_,tail,eq,_,_⟩ := q.split ut
  have sub : U ⊆ T := Set.subset_union_right.trans eq.subset
  have full := (show Path N z u e A from r).merge tail
    ((Set.inter_subset_inter_right _ sub).trans meet)
  have uw := clos z zw y yw _ _ full
    (Set.union_subset (inc.trans (l.trans s)) (sub.trans (t.trans Set.sdiff_subset))) (.inl r.right)
  exact (t ut).2 (only ⟨inc r.right,uw⟩)

def Ports (N : Net Γ V) (C : I → Set V) :=
  {x | ∃ i j, i ≠ j ∧ x ∈ C i ∧ ∃ y ∈ C j, ∃ b, N.adj x y b}

structure Linked (N : Net Γ V) (C : I → Set V) : Prop extends Branches N C where
  link : ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, ∃ b, N.adj x y b

theorem Linked.solid [Finite V] [Nontrivial I] (h : Linked N C) (sub : ∀ i, C i ⊆ D) :
    Solid N D (Ports N C) := by
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨i,j,_,mem,_⟩
    exact sub i mem
  · obtain ⟨i,j,ne⟩ := exists_pair_ne I
    obtain ⟨x,hx,y,hy,b,e⟩ := h.link _ _ ne
    exact ⟨x,⟨i,j,ne,hx,y,hy,b,e⟩,y,⟨j,i,ne.symm,hy,x,hx,-b,N.symm e⟩,N.ne e⟩
  intro H size
  have near : ∀ x ∈ Ports N C \ H, ∃ i, C i ⊆ D \ H ∧ ∃ u ∈ C i, Joined N (D \ H) x u := by
    rintro x ⟨⟨i,j,ne,hx,y,hy,b,e⟩,out⟩
    by_cases dis : Disjoint (C i) H
    · exact ⟨i,fun _ m ↦ ⟨sub _ m, Set.disjoint_left.mp dis m⟩,x,hx,.refl ⟨sub _ hx,out⟩⟩
    obtain ⟨v,hv,vh⟩ := Set.not_disjoint_iff.mp dis
    have inc : C j ⊆ D \ H := by
      intro u hu
      refine ⟨sub _ hu,fun uh ↦ ?_⟩
      have diff : v ≠ u := fun e ↦ ne (apart_inj h.apart hv (e.symm ▸ hu))
      have le := Set.ncard_le_ncard
        (show ({v,u} : Set V) ⊆ H from Set.insert_subset vh (Set.singleton_subset_iff.mpr uh))
      rw [Set.ncard_pair diff] at le
      omega
    exact ⟨j,inc,y,hy,.single e ⟨sub _ hx,out⟩ (inc hy)⟩
  intro x hx y hy
  obtain ⟨i,si,u,hu,p⟩ := near x hx
  obtain ⟨j,sj,v,hv,q⟩ := near y hy
  refine (p.trans ?_).trans q.symm
  by_cases same : i = j
  · subst j
    exact (h.conn i _ hu _ hv).mono si
  obtain ⟨w,hw,z,hz,b,adj⟩ := h.link i j same
  exact (((h.conn i _ hu _ hw).mono si).extend adj (sj hz)).trans
    ((h.conn j _ hz _ hv).mono sj)

theorem IsBlock.closed [Finite V] (h : IsBlock N D B) : Closed N D B := by
  intro x hx y hy b S q sub
  obtain ⟨U,s,k⟩ := ((h.2.1.solid h.1).close hx hy q sub).extend
  exact Set.subset_union_right.trans (s.trans (h.2.2 U k.1 k.2.1 (Set.subset_union_left.trans s)))

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
