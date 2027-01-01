import GeneralDeltaIP.Paper3.WallProgramPortals

/-! # Inclusion minimal branch wiring is a physical subdivision -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot

namespace Wiring

variable {M V E H : Type} {a b : M → V} {X Y : Set M} {l r : E → H} {R : H → Set V}


open Interior

variable [_root_.LinearOrder M]

def first (a b : M → V) (A B : Set V) (e : M) :=
  crosses a b A B e ∧ ∀ j, crosses a b A B j → e ≤ j

def locks (a b : M → V) (l r : E → H) (R : H → Set V) :=
  {e | ∃ i, first a b (R (l i)) (R (r i)) e}

def full (a b : M → V) (l r : E → H) (R : H → Set V) :=
  {e | (∃ h, a e ∈ R h ∧ b e ∈ R h) ∨ e ∈ locks a b l r R}

theorem initial (g : Model a b Set.univ l r R) :
    viable a b R (locks a b l r R) (full a b l r R) := by
  refine ⟨fun e he ↦ Or.inr he,fun i ↦ ?_⟩
  obtain ⟨c,hc⟩ := g.live i
  refine ⟨c,hc,fun x hx w hw ↦ g.tied i w ?_ c hc x hx.1⟩
  rintro p hp q hq ⟨e,_,he⟩
  apply hw p hp q hq
  refine ⟨e,Or.inl ⟨i,?_⟩,he⟩
  rcases he with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k,hp,hq]

theorem locked [Fintype M] (g : Model a b Set.univ l r R) (i : E) :
    ∃ e, first a b (R (l i)) (R (r i)) e := by
  let S : Set M := {e | crosses a b (R (l i)) (R (r i)) e}
  have ne : S.toFinset.Nonempty := by
    obtain ⟨x,hx,y,hy,e,_,h⟩ := g.crosses i
    refine ⟨e,Set.mem_toFinset.mpr ?_⟩
    rcases h with ⟨h,k⟩|⟨h,k⟩ <;> simp [S,crosses,h,k,hx,hy]
  exact ⟨_,Set.mem_toFinset.mp (S.toFinset.min'_mem ne),
    fun j hj ↦ S.toFinset.min'_le j (Set.mem_toFinset.mpr hj)⟩

theorem uniqueness (g : Model a b Set.univ l r R) (dist : BoxGrid.Distinct l r)
    {i : E} {e : M} (he : first a b (R (l i)) (R (r i)) e)
    (j : M) (hj : j ∈ full a b l r R) (cross : crosses a b (R (l i)) (R (r i)) j) :
    j = e := by
  rcases hj with ⟨h,p,q⟩|⟨k,hk⟩
  · exfalso
    apply dist.1 i
    rcases cross with ⟨s,t⟩|⟨s,t⟩
    · exact (g.apart _ _ _ s p).trans (g.apart _ _ _ q t)
    exact (g.apart _ _ _ s q).trans (g.apart _ _ _ p t)
  have ik : i = k := by
    apply dist.2
    rcases cross with ⟨s,t⟩|⟨s,t⟩ <;> rcases hk.1 with ⟨p,q⟩|⟨p,q⟩
    · exact .inl ⟨g.apart _ _ _ s p,g.apart _ _ _ t q⟩
    · exact .inr ⟨g.apart _ _ _ s q,g.apart _ _ _ t p⟩
    · exact .inr ⟨g.apart _ _ _ s q,g.apart _ _ _ t p⟩
    exact .inl ⟨g.apart _ _ _ s p,g.apart _ _ _ t q⟩
  subst k
  exact le_antisymm (hk.2 e he.1) (he.2 j cross)

omit [_root_.LinearOrder M] in
theorem ends {e : M} {A B : Set V} (p : crosses a b A B e) :
    ∃ x ∈ A, ∃ y ∈ B, join a b e x y := by
  rcases p with ⟨s,t⟩|⟨s,t⟩
  · exact ⟨_,s,_,t,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,s,_,t,.inr ⟨rfl,rfl⟩⟩

theorem restricted [Fintype M] (g : Model a b Set.univ l r R)
    (h : viable a b R (locks a b l r R) X) :
    ∃ T, Model a b X l r T ∧ ∀ i, T i ⊆ R i := by
  choose c hc run using h.2
  let T := fun i ↦ sector a b X (R i) {c i}
  have comp (i) : Component a b X (R i) {c i} (T i) :=
    makeComponent _ _ _ _ _ (Set.singleton_subset_iff.mpr (hc i))
      (by rintro _ _ _ rfl _ rfl; rfl)
  refine ⟨T,⟨fun i ↦ ⟨_,(comp i).contains (Set.mem_singleton _)⟩,
    fun i j x p q ↦ g.apart i j x ((comp i).within p) ((comp j).within q),
    fun i ↦ (comp i).tied,fun i ↦ ?_⟩,fun i ↦ (comp i).within⟩
  obtain ⟨e,he⟩ := locked g i
  obtain ⟨x,hx,y,hy,j⟩ := ends he.1
  have ke : e ∈ locks a b l r R := ⟨i,he⟩
  refine ⟨x,Connects.sector (hc _) hx (run _ _ ⟨hx,e,ke,?_⟩),
    y,Connects.sector (hc _) hy (run _ _ ⟨hy,e,ke,?_⟩),e,h.1 ke,j⟩
  · exact j.imp And.left And.right
  exact j.symm.imp And.left And.right

theorem retained (g : Model a b Set.univ l r R) (dist : BoxGrid.Distinct l r)
    (sub : Y ⊆ full a b l r R) {o : H → V} (base : ∀ i, o i ∈ R i)
    (path : ∀ i, Connects a b Y (R (l i) ∪ R (r i)) (o (l i)) (o (r i))) :
    viable a b R (locks a b l r R) Y := by
  have visit (e) (he : e ∈ locks a b l r R) :
      e ∈ Y ∧ ∀ h z, z ∈ R h → (a e = z ∨ b e = z) → Connects a b Y (R h) (o h) z := by
    obtain ⟨i,hi⟩ := he
    obtain ⟨x,hx,y,hy,j⟩ := ends hi.1
    have dis : Disjoint (R (l i)) (R (r i)) :=
      Set.disjoint_left.mpr fun z p q ↦ dist.1 i (g.apart _ _ z p q)
    have only := fun f (hf : f ∈ Y) ↦ uniqueness g dist hi f (sub hf)
    obtain ⟨hit,left⟩ := portal dis (base _) (base _) hx hy j only (path i)
    have right := (portal dis.symm (base _) (base _) hy hx (show join a b e y x from j.symm)
      (fun f hf h ↦ only f hf (h.symm.imp And.symm And.symm))
      (by rw [Set.union_comm]; exact fun w p ↦ (path i w p).symm)).2
    refine ⟨hit,fun h z hz eq ↦ ?_⟩
    have either : z = x ∨ z = y := by rcases j with ⟨p,q⟩|⟨p,q⟩ <;> grind
    rcases either with rfl|rfl
    · rw [g.apart _ _ _ hz hx]
      exact left
    rw [g.apart _ _ _ hz hy]
    exact right
  refine ⟨fun e he ↦ (visit e he).1,fun i ↦ ⟨_,base i,?_⟩⟩
  rintro x ⟨hx,e,he,j⟩
  exact (visit e he).2 i x hx j

theorem minimal [Fintype M] [Fintype E] (g : Model a b Set.univ l r R)
    (dist : BoxGrid.Distinct l r) (thin : ThinGraph l r)
    (sub : X ⊆ full a b l r R) (h : viable a b R (locks a b l r R) X)
    (small : ∀ Y ⊆ X, viable a b R (locks a b l r R) Y → X ⊆ Y) :
    ∃ T : Mapping a b Set.univ l r, Set.range T.steps = X := by
  obtain ⟨P,model,inside⟩ := restricted g h
  obtain ⟨T,o,base,path⟩ := capture dist thin model
  have le : Set.range T.steps ⊆ X := Set.range_subset_iff.mpr T.sub
  refine ⟨⟨T.d,T.nodes,T.steps,T.vertices,T.edges,fun _ ↦ Set.mem_univ _,T.reads⟩,
    Set.Subset.antisymm le (small _ le ?_)⟩
  exact retained g dist (le.trans sub) (fun i ↦ inside i (base i))
    fun i ↦ (path i).shrink (Set.union_subset_union (inside _) (inside _))

end Wiring

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
