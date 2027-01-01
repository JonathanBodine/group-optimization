import GeneralDeltaIP.AstraRegular.GRuns
import GeneralDeltaIP.SignedNormalize.Basic

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

variable {S D : Set V} {x y : V}

/-- Find an edge to the current frontier of a spanning tree. -/
theorem frontier (p : Joined (G.net 0) S x y) (hx : x ∈ D) (hy : y ∉ D) :
    ∃ u ∈ D, ∃ v ∈ S, v ∉ D ∧ ∃ b, (G.net 0).adj u v b := by
  have reach := p.reaches
  clear p
  induction reach with
  | refl => exact False.elim (hy hx)
  | @tail u v _ edge ih =>
    by_cases hu : u ∈ D
    · exact ⟨u,hu,v,edge.2,hy,edge.1⟩
    exact ih hu

theorem makeZero [Finite V] (active : S.Nonempty) (h : Connected (G.net 0) S) :
    ∃ q, Connected (G.net q).zeros S := by
  let family : Set (Set V) := {D | D ⊆ S ∧ D.Nonempty ∧ ∃ p, Connected (G.net p).zeros D}
  have init : family.Nonempty := by
    obtain ⟨x,hx⟩ := active
    refine ⟨{x},Set.singleton_subset_iff.mpr hx,Set.singleton_nonempty x,0,?_⟩
    rintro u (rfl : u = x) v (rfl : v = u)
    exact Joined.refl (Set.mem_singleton _)
  obtain ⟨D,⟨sub,nonempty,p,conn⟩,maximal⟩ :=
    Set.exists_max_image family Set.ncard family.toFinite init
  suffices S ⊆ D by rw [Set.Subset.antisymm this sub]; exact ⟨p,conn⟩
  intro y hy
  by_contra out
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨u,hu,v,hv,new,b,edge⟩ := frontier (h x (sub hx) y hy) hx out
  let q := Function.update p v (p u + b)
  have old : Set.EqOn q p D := fun {w} hw ↦
    Function.update_of_ne (fun e : w = v ↦ new (e ▸ hw)) _ _
  have fix : (G.net q).zeros.adj u v 0 :=
    Graph.fix (c := p u) edge (by simp [old hu]) (by simp [q])
  have toV (w) (hw : w ∈ insert v D) : Joined (G.net q).zeros (insert v D) w v := by
    rcases hw with rfl|mem
    · exact Joined.refl (Set.mem_insert _ _)
    exact ((conn.agree old w mem u hu).mono (Set.subset_insert _ _)).extend fix (Set.mem_insert _ _)
  have grow : insert v D ∈ family :=
    ⟨Set.insert_subset hv sub,Set.insert_nonempty ..,q,fun _ hw _ hz ↦
      (toV _ hw).trans (toV _ hz).symm⟩
  exact (Set.ncard_lt_ncard (Set.ssubset_insert new) (Set.toFinite _)).not_ge (maximal _ grow)

theorem Branches.normalize [Finite V] (h : Branches (G.net 0) C) :
    ∃ p, Branches (G.net p).zeros C := by
  choose f conn using fun i ↦ makeZero (h.active i) (h.conn i)
  obtain ⟨p,hp⟩ := glue h.apart f
  exact ⟨p,h.active,h.apart,fun i ↦ (conn i).agree (hp i)⟩

theorem rectangleMinor [Finite Γ] {n : ℕ} (h : Branches (G.net p).zeros C)
    (l r : Fin n ↪ I) (ne : ∀ i j, l i ≠ r j) (b : Γ)
    (cross : ∀ i j, ∃ e, G.tail e ∈ C (l i) ∧ G.head e ∈ C (r j) ∧ G.label p e = b) :
    ∃ S, Clique G ⊥ n S := by
  let W := ⋃ j, C (r j)
  let q (v) := if v ∈ W then p v + b else p v
  have left (i) (x) (hx : x ∈ C (l i)) : q x = p x + 0 := by
    have out : x ∉ W := by
      intro mem
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
      exact ne i j (apart_inj h.apart hx hj)
    simp [q,out]
  have right (j) (y) (hy : y ∈ C (r j)) : q y = p y + b := by
    have mem : y ∈ W := Set.mem_iUnion.mpr ⟨j,hy⟩
    simp [q,mem]
  let D (i) := C (l i) ∪ C (r i)
  have zero (i j) : ∃ e, G.tail e ∈ C (l i) ∧ G.head e ∈ C (r j) ∧ G.label q e = 0 := by
    obtain ⟨e,ht,hh,val⟩ := cross i j
    exact ⟨e,ht,hh,by rw [Graph.read e (left _ _ ht) (right _ _ hh),val,add_zero,sub_self]⟩
  have br : Branches (G.net q).zeros D := by
    refine ⟨fun _ ↦ (h.active _).mono Set.subset_union_left,?_,?_⟩
    · intro i j diff
      exact Disjoint.sup_left
        (Disjoint.sup_right (h.apart (l.injective.ne diff)) (h.apart (ne i j)))
        (Disjoint.sup_right (h.apart (ne j i).symm) (h.apart (r.injective.ne diff)))
    · intro i
      obtain ⟨e,ht,hh,val⟩ := zero i i
      have diff : G.tail e ≠ G.head e :=
        fun eq ↦ ne i i (apart_inj h.apart ht (eq.symm ▸ hh))
      exact ((h.conn _).shift (left i)).join ((h.conn _).shift (right i))
        (c := 0) ⟨_,ht,_,hh,⟨diff,e,.inl ⟨rfl,rfl,val⟩⟩,rfl⟩
  have links : Links G q D Set.univ ⊥ := by
    intro i j _ a ha
    obtain ⟨e,ht,hh,val⟩ := zero i j
    exact ⟨e,Set.mem_univ _,.inl ht,.inr hh,val.trans (show a = 0 from ha).symm⟩
  obtain ⟨S,_,done⟩ := links.minor br
  exact ⟨S,done⟩

theorem monochromatic (Γ : Type) [AddCommGroup Γ] [Fintype Γ] (n : ℕ) :
    ∃ l, ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph Γ V E), Underlying G l →
      ∃ S, Clique G ⊥ n S := by
  obtain ⟨l,select⟩ := Signed.Normalizing.select (Bool × Γ) (Fin n)
  refine ⟨l,?_⟩
  rintro V E _ _ G ⟨C,h,complete⟩
  obtain ⟨p,hp⟩ := h.normalize
  have one (i j) : ∃ c : Bool × Γ, i ≠ j → ∃ e, G.label p e = c.2 ∧
      (if c.1 then G.tail e ∈ C i ∧ G.head e ∈ C j else G.tail e ∈ C j ∧ G.head e ∈ C i) := by
    by_cases ne : i = j
    · exact ⟨(false,0),fun d ↦ False.elim (d ne)⟩
    obtain ⟨x,hx,y,hy,b,_,e,⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩⟩ := complete i j ne
    · exact ⟨(true,G.label p e),fun _ ↦ ⟨e,rfl,hx,hy⟩⟩
    exact ⟨(false,G.label p e),fun _ ↦ ⟨e,rfl,hy,hx⟩⟩
  choose color spec using one
  obtain ⟨u,v,⟨s,b⟩,ne,eq⟩ := select color
  have all (i j) := spec _ _ (ne i j)
  cases s
  · apply rectangleMinor hp v u (fun i j ↦ (ne j i).symm) b
    intro i j
    have t := all j i
    rw [eq] at t
    obtain ⟨e,val,x,y⟩ := t
    exact ⟨e,x,y,val⟩
  · apply rectangleMinor hp u v ne b
    intro i j
    have t := all i j
    rw [eq] at t
    obtain ⟨e,val,x,y⟩ := t
    exact ⟨e,x,y,val⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
