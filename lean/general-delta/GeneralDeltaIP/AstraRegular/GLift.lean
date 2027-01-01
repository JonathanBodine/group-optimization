import GeneralDeltaIP.AstraRegular.GSmall

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

variable {q : V → Γ} {x y : V} {b c : Γ} {S : Set V}

theorem Graph.read (e : E) (hx : q (G.tail e) = p (G.tail e) + c)
    (hy : q (G.head e) = p (G.head e) + b) : G.label q e = G.label p e + c - b := by
  unfold Graph.label
  rw [hx,hy]
  abel

theorem Graph.fix (e : (G.net p).adj x y b) (hx : q x = p x + c)
    (hy : q y = p y + (c+b)) : (G.net q).zeros.adj x y 0 := by
  obtain ⟨ne,i,⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩⟩ := e
  · exact ⟨⟨ne,i,.inl ⟨rfl,rfl,by rw [Graph.read i hx hy,h]; abel⟩⟩,rfl⟩
  exact ⟨⟨ne,i,.inr ⟨rfl,rfl,by rw [Graph.read i hy hx,h]; abel⟩⟩,rfl⟩

theorem Connected.shift (h : Connected (G.net p).zeros S)
    (same : ∀ x ∈ S, q x = p x + c) : Connected (G.net q).zeros S := by
  intro x hx y hy
  obtain ⟨d,T,sub,path⟩ := h _ hx _ hy
  refine ⟨d,T,sub,path.transfer ?_⟩
  rintro u hu v hv b ⟨e,rfl⟩
  exact Graph.fix e (same u (sub hu)) (by rw [add_zero,same v (sub hv)])

theorem Connected.agree (h : Connected (G.net p).zeros S)
    (same : Set.EqOn q p S) : Connected (G.net q).zeros S :=
  h.shift (c := 0) (fun _ hx ↦ by rw [same hx,add_zero])

theorem glue (sep : Pairwise fun i j ↦ Disjoint (C i) (C j)) (f : I → V → Γ) :
    ∃ q, ∀ i, Set.EqOn q (f i) (C i) := by
  let q (x : V) := if h : ∃ i, x ∈ C i then f h.choose x else 0
  refine ⟨q,?_⟩
  intro i x hx
  have mem : ∃ j, x ∈ C j := ⟨i,hx⟩
  have e := apart_inj sep mem.choose_spec hx
  simp only [q,dite_eq_left mem,e]

variable {F : Set I} {π : V → V} {r : I → V}

theorem Snap.connected (snap : Snap C r F π) (root : Rooted (G.net p) C r)
    (v : V) : Connected (G.net p).zeros (π ⁻¹' {v}) := by
  by_cases ex : ∃ i ∈ F, r i = v
  · obtain ⟨i,f,rfl⟩ := ex
    have eq : π ⁻¹' {r i} = C i := by
      apply Set.Subset.antisymm _ (fun x m ↦ snap.1 i f x m)
      intro x hx
      change π x = r i at hx
      by_contra out
      have off : x ∈ beyond C F := fun j u m ↦
        out (root.inj ((snap.1 j u x m).symm.trans hx) ▸ m)
      rw [snap.2 x off] at hx
      exact out (hx.symm ▸ root.root i)
    rw [eq]
    exact root.tree i
  have unique (x) (m : x ∈ π ⁻¹' {v}) : x = v := by
    have off : x ∈ beyond C F := fun j f t ↦ ex ⟨j,f,(snap.1 j f x t).symm.trans m⟩
    exact (snap.2 x off).symm.trans m
  intro x hx y hy
  rw [← (unique x hx).trans (unique y hy).symm]
  exact Joined.refl hx

/-- Lift a path of the collapsed graph, fixing all traversed edges at zero.
The desired offset at the first fibre uniquely prescribes the final offset. -/
theorem Trip.lift {w n} (path : Trip ((G.net p).image π) w x y b S n)
    (conn : ∀ v, Connected (G.net p).zeros (π ⁻¹' {v})) (c : Γ) :
    ∃ q, Connected (G.net q).zeros (π ⁻¹' S) ∧
      (∀ u, π u = x → q u = p u + c) ∧ (∀ u, π u = y → q u = p u + (c+b)) := by
  induction path generalizing c with
  | nil x =>
    exact ⟨fun u ↦ p u + c,(conn x).shift (c := c) (fun _ _ ↦ rfl),
      fun _ _ ↦ rfl,fun _ _ ↦ by rw [add_zero]⟩
  | @step x z y a b S n adj away tail ih =>
    obtain ⟨q,h,hz,hy⟩ := ih (c+a)
    let f (v) := if π v = x then p v + c else q v
    have old : Set.EqOn f q (π ⁻¹' S) := by
      intro v hv
      have ne : π v ≠ x := fun e ↦ away (e ▸ (show π v ∈ S from hv))
      simp [f,ne]
    have fresh (u) (e : π u = x) : f u = p u + c := by simp [f,e]
    refine ⟨f,?_,fresh,?_⟩
    · obtain ⟨ne,u,v,hu,hv,e⟩ := adj
      have mem : v ∈ π ⁻¹' S := show π v ∈ S from hv.symm ▸ tail.left
      have eq : π ⁻¹' insert x S = π ⁻¹' {x} ∪ π ⁻¹' S := by rfl
      rw [eq]
      exact ((conn x).shift (c := c) fresh).join (h.agree old)
        (c := 0) ⟨u,hu,v,mem,Graph.fix e (fresh u hu) ((old mem).trans (hz v hv))⟩
    · intro v hv
      have mem : v ∈ π ⁻¹' S := show π v ∈ S from hv.symm ▸ tail.right
      rw [old mem,hy v hv,add_assoc c]

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
