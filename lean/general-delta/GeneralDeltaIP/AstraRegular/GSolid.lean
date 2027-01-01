import GeneralDeltaIP.AstraRegular.GLinks

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

/-- Connectivity measured in the ambient graph. Maximizing makes this
equivalent to the usual induced definition of a block. -/
structure Solid (N : Net Γ V) (D B : Set V) : Prop where
  sub : B ⊆ D
  two : B.Nontrivial
  reach : ∀ H : Set V, H.ncard ≤ 1 → ∀ x ∈ B \ H, ∀ y ∈ B \ H, Joined N (D \ H) x y

variable [Finite V] {N : Net Γ V} {D B W : Set V}

theorem TwoConnected.solid (h : TwoConnected N B) (s : B ⊆ D) : Solid N D B := by
  refine ⟨s,h.1,?_⟩
  intro H size
  by_cases he : H = ∅
  · subst H
    simp only [Set.sdiff_empty]
    exact fun x hx y hy ↦ (h.2.1 _ hx _ hy).mono s
  obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr he
  have pos := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hv)
  rw [Set.ncard_singleton] at pos
  obtain ⟨z,rfl⟩ := Set.ncard_eq_one.mp (show H.ncard = 1 by omega)
  exact fun x hx y hy ↦ (h.2.2 z _ hx _ hy).mono (Set.sdiff_subset_sdiff_left s)

omit [Finite V] in
theorem Solid.join (h : Solid N D B) {x y} (hx : x ∈ B) (hy : y ∈ B) : Joined N D x y := by
  simpa using h.reach ∅ (by simp) x (by simp [hx]) y (by simp [hy])

omit [Finite V] in
theorem Solid.enlarge (h : Solid N D B) (s : W ⊆ D)
    (fan : ∀ H : Set V, H.ncard ≤ 1 → ∀ z ∈ W \ H, ∃ x ∈ B \ H, Joined N (D \ H) z x) :
    Solid N D (B ∪ W) := by
  refine ⟨Set.union_subset h.sub s,h.two.mono Set.subset_union_left,?_⟩
  intro H size
  have f : ∀ z ∈ (B ∪ W) \ H, ∃ x ∈ B \ H, Joined N (D \ H) z x := by
    rintro z ⟨hz|hz,nz⟩
    · exact ⟨z,⟨hz,nz⟩,.refl ⟨h.sub hz,nz⟩⟩
    exact fan H size z ⟨hz,nz⟩
  intro x hx y hy
  obtain ⟨u,hu,p⟩ := f x hx
  obtain ⟨v,hv,q⟩ := f y hy
  exact (p.trans (h.reach H size u hu v hv)).trans q.symm

theorem Solid.union (h : Solid N D B) (k : Solid N D W) (overlap : (B ∩ W).Nontrivial) :
    Solid N D (B ∪ W) := by
  apply h.enlarge k.sub
  intro H size z hz
  have ex : ∃ x ∈ B ∩ W, x ∉ H := by
    by_contra! sub
    obtain ⟨x,hx,y,hy,ne⟩ := overlap
    have le := Set.ncard_le_ncard (show ({x,y} : Set V) ⊆ H from
      Set.insert_subset (sub _ hx) (Set.singleton_subset_iff.mpr (sub _ hy)))
    rw [Set.ncard_pair ne] at le
    omega
  obtain ⟨x,⟨hb,hw⟩,out⟩ := ex
  exact ⟨x,⟨hb,out⟩,k.reach H size _ hz _ ⟨hw,out⟩⟩

theorem Solid.close (h : Solid N D B) {x y b S} (hx : x ∈ B) (hy : y ∈ B)
    (q : Path N x y b S) (sub : S ⊆ D) : Solid N D (B ∪ S) := by
  apply h.enlarge sub
  intro H size z hz
  obtain ⟨a,c,L,T,l,r,eq,meet,_⟩ := q.split hz.1
  have dis : Disjoint L H ∨ Disjoint T H := by
    by_contra! ne
    obtain ⟨u,hu,mu⟩ := Set.not_disjoint_iff.mp ne.1
    obtain ⟨v,hv,mv⟩ := Set.not_disjoint_iff.mp ne.2
    by_cases same : u = v
    · subst v
      have e : u = z := meet.subset ⟨hu,hv⟩
      exact hz.2 (e ▸ mu)
    have le := Set.ncard_le_ncard (show ({u,v} : Set V) ⊆ H from
      Set.insert_subset mu (Set.singleton_subset_iff.mpr mv))
    rw [Set.ncard_pair same] at le
    omega
  rcases dis with d|d
  · exact ⟨x,⟨hx,Set.disjoint_left.mp d l.left⟩,_,_,fun _ t ↦
      ⟨sub (eq.subset (.inl t)),Set.disjoint_left.mp d t⟩,l.reverse⟩
  exact ⟨y,⟨hy,Set.disjoint_left.mp d r.right⟩,_,_,fun _ t ↦
    ⟨sub (eq.subset (.inr t)),Set.disjoint_left.mp d t⟩,r⟩

theorem Solid.extend (h : Solid N D B) : ∃ U, B ⊆ U ∧ IsBlock N D U := by
  let f : Set (Set V) := {U | B ⊆ U ∧ Solid N D U}
  obtain ⟨U,⟨inc,k⟩,max⟩ := Set.exists_max_image f Set.ncard f.toFinite ⟨B,Set.Subset.rfl,h⟩
  have full (W) (s : U ⊆ W) (w : Solid N D W) : W ⊆ U :=
    (Set.eq_of_subset_of_ncard_le s (max W ⟨inc.trans s,w⟩)).ge
  have clos : Closed N D U := fun x hx y hy b S q sd ↦
    Set.subset_union_right.trans (full _ Set.subset_union_left (k.close hx hy q sd))
  refine ⟨U,inc,k.sub,⟨k.two,?_,?_⟩,fun W sw tw su ↦ full W su (tw.solid sw)⟩
  · intro x hx y hy
    obtain ⟨b,S,s,q⟩ := k.join hx hy
    exact ⟨b,S,clos _ hx _ hy b S q s,q⟩
  · intro z x hx y hy
    obtain ⟨b,S,s,q⟩ := k.reach {z} (by simp) x hx y hy
    have inside := clos _ hx.1 _ hy.1 b S q (s.trans Set.sdiff_subset)
    exact ⟨b,S,fun v hv ↦ ⟨inside hv,(s hv).2⟩,q⟩

theorem IsBlock.unique (a : IsBlock N D B) (b : IsBlock N D W)
    (overlap : (B ∩ W).Nontrivial) : B = W := by
  obtain ⟨U,s,k⟩ := ((a.2.1.solid a.1).union (b.2.1.solid b.1) overlap).extend
  obtain ⟨l,r⟩ := Set.union_subset_iff.mp s
  exact Set.Subset.antisymm (l.trans (b.2.2 U k.1 k.2.1 r)) (r.trans (a.2.2 U k.1 k.2.1 l))

theorem Majority.unique [Finite E] (a : Majority G D B R) (b : Majority G D W R) : B = W := by
  let edges (U : Set V) := {e ∈ R | G.tail e ∈ U ∧ G.head e ∈ U ∧ G.tail e ≠ G.head e}
  have hit : ¬ Disjoint (edges B) (edges W) := by
    intro dis
    have le := Set.ncard_le_ncard (show edges B ∪ edges W ⊆ R from
      Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
    rw [Set.ncard_union_eq dis] at le
    have h : R.ncard < 2 * (edges B).ncard := a.2
    have k : R.ncard < 2 * (edges W).ncard := b.2
    omega
  obtain ⟨e,u,v⟩ := Set.not_disjoint_iff.mp hit
  exact a.1.unique b.1 ⟨_,⟨u.2.1,v.2.1⟩,_,⟨u.2.2.1,v.2.2.1⟩,u.2.2.2⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
