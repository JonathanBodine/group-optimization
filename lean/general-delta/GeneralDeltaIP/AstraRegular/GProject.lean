import GeneralDeltaIP.AstraRegular.GPorts

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

variable {Δ : Type} [AddCommGroup Δ] {N : Net Γ V} {M : Net Δ V} {D B : Set V}
  {x y : V} {b : Γ} {S : Set V} {r : I → V}

def Under (N : Net Γ V) (M : Net Δ V) := ∀ ⦃x y b⦄, N.adj x y b → ∃ d, M.adj x y d

theorem Trip.under {w n} (h : Trip N w x y b S n) (sub : Under N M) :
    ∃ d, Path M x y d S := by
  induction h with
  | nil => exact ⟨_,.nil _⟩
  | step adj away tail ih =>
    obtain ⟨_,e⟩ := sub adj
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.step e away q⟩

theorem Path.under (h : Path N x y b S) (sub : Under N M) : ∃ d, Path M x y d S :=
  Trip.under h sub

theorem Connected.under (h : Connected N B) (sub : Under N M) : Connected M B := by
  intro x hx y hy
  obtain ⟨_,S,s,t⟩ := h _ hx _ hy
  obtain ⟨d,t⟩ := t.under sub
  exact ⟨d,S,s,t⟩

theorem Closed.under (h : Closed M D B) (sub : Under N M) : Closed N D B := by
  intro x hx y hy b S t s
  obtain ⟨d,t⟩ := t.under sub
  exact h _ hx _ hy d S t s

theorem Graph.parallel (G : Graph Γ V E) (p q : V → Γ) : Under (G.net p) (G.net q) := by
  rintro x y b ⟨ne,e,⟨hx,hy,_⟩|⟨hy,hx,_⟩⟩
  · exact ⟨_,ne,e,.inl ⟨hx,hy,rfl⟩⟩
  exact ⟨-G.label q e,ne,e,.inr ⟨hy,hx,by rw [neg_neg]⟩⟩

def Net.map (N : Net Γ V) (φ : Γ →+ Δ) : Net Δ V where
  adj x y d := ∃ b, N.adj x y b ∧ φ b = d
  ne := by
    rintro x y d ⟨b,h,_⟩
    exact N.ne h
  symm := by
    rintro x y d ⟨b,h,rfl⟩
    exact ⟨_,N.symm h,map_neg _ _⟩

theorem Trip.map {w n} (h : Trip N w x y b S n) (φ : Γ →+ Δ) :
    Path (N.map φ) x y (φ b) S := by
  induction h with
  | nil => rw [map_zero]; exact .nil _
  | step adj away _ ih =>
    rw [map_add]
    exact .step ⟨_,adj,rfl⟩ away ih

theorem Rooted.map (h : Rooted N C r) (φ : Γ →+ Δ) : Rooted (N.map φ) C r := by
  have edge {x y} (e : N.adj x y 0) : (N.map φ).adj x y 0 := ⟨_,e,map_zero _⟩
  refine ⟨⟨h.active,h.apart,?_,?_⟩,h.root,?_⟩
  · intro i
    apply (h.tree i).under
    rintro x y b ⟨e,rfl⟩
    exact ⟨_,edge e,rfl⟩
  · intro i j ne
    obtain ⟨x,hx,y,hy,e⟩ := h.link i j ne
    exact ⟨x,hx,y,hy,edge e⟩
  · intro i j l ij il jl
    obtain ⟨x,y,S,path,s,hx,⟨u,hu,e⟩,v,hv,f⟩ := h.cross i j l ij il jl
    exact ⟨x,y,S,by simpa using Trip.map path φ,s,hx,⟨u,hu,edge e⟩,v,hv,edge f⟩

theorem Closed.original (h : Closed ((G.net p).map (QuotientAddGroup.mk' L)) D B) :
    Closed (G.net 0) D B := by
  apply h.under
  intro x y b e
  obtain ⟨d,m⟩ := G.parallel 0 p e
  exact ⟨_,d,m,rfl⟩

theorem Balanced.original {q : V → Γ ⧸ L}
    (h : Balanced ((G.net p).map (QuotientAddGroup.mk' L)) B q) : BalancedOn G L B := by
  let φ := QuotientAddGroup.mk' L
  choose f hf using fun x ↦ (QuotientAddGroup.mk'_surjective L) (q x)
  refine ⟨p+f,?_⟩
  intro e ht hh ne
  have eq := h _ ht _ hh (φ (G.label p e)) ⟨_,⟨ne,e,.inl ⟨rfl,rfl,rfl⟩⟩,rfl⟩
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change φ (G.label (p+f) e) = 0
  have calcLabel : G.label (p+f) e = G.label p e + f (G.tail e) - f (G.head e) := by
    simp only [Graph.label,Pi.add_apply]
    abel
  rw [calcLabel,map_sub,map_add,eq]
  simp only [φ,hf,sub_add_cancel,sub_self]

theorem Trip.unmap {π : V → V} {φ : Γ →+ Δ} {d w n}
    (h : Trip ((N.map φ).image π) w x y d S n) :
    ∃ b, Path (N.image π) x y b S ∧ φ b = d := by
  induction h with
  | nil => exact ⟨_,Path.nil _,map_zero _⟩
  | step adj away tail ih =>
    obtain ⟨b,path,eq⟩ := ih
    obtain ⟨ne,u,v,hu,hv,a,e,ea⟩ := adj
    exact ⟨a+b,Path.step ⟨ne,u,v,hu,hv,e⟩ away path,by rw [map_add,eq,ea]⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
