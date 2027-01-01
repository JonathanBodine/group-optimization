import GeneralDeltaIP.AstraWalks.Compress
import GeneralDeltaIP.AstraWalks.Grid
import GroupOptimization.Digraph.Menger

/-! # Menger with capacities only at object nodes -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

theorem ofWalk {U : Type} {D : Digraph U} (Q : DirWalk D) :
    fromTo D Q.start Q.finish Q.verts :=
  ⟨List.head?_eq_some_head Q.nonempty,List.getLast?_eq_some_getLast Q.nonempty,Q.chain⟩

theorem avoid {U : Type} {D : Digraph U} {x y : U} {L : List U} {X : Finset U}
    (h : fromTo D x y L) (a : ∀ z ∈ L, z ∉ X) : WalkAvoiding D x y X := by
  have n : L ≠ [] := by rintro rfl; simp [fromTo] at h
  exact ⟨⟨L,n,h.2.2⟩,Option.some.inj ((List.head?_eq_some_head n).symm.trans h.1),
    Option.some.inj ((List.getLast?_eq_some_getLast n).symm.trans h.2.1),a⟩

variable [Fintype V] [Fintype I] [Fintype P]

omit [Fintype V] in
theorem liftSimple (Q : DirPath (steps f p)) :
    ∃ R : DirPath (walkGraph f p), R.start = .inl Q.start ∧ R.finish = .inl Q.finish ∧
      ∀ x, Sum.inl x ∈ R.verts → x ∈ Q.verts := by
  let X := (univ.filter fun x ↦ x ∉ Q.verts).image (Sum.inl : Node I P → Place V I P)
  obtain ⟨a,e⟩ := up (ofWalk Q.toDirWalk)
  have h : WalkAvoiding (walkGraph f p) (.inl Q.start) (.inl Q.finish) X := by
    refine avoid a ?_
    intro z u m
    obtain ⟨w,n,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp n).2 (e ▸ in_node.mp u)
  obtain ⟨R,l,r,d⟩ := walkAvoiding_simple h
  exact ⟨R,l,r,fun x m ↦ Classical.byContradiction fun n ↦
    d _ m (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x,n⟩))⟩

theorem nodeMenger : NodeMenger := by
  intro V I P _ _ _ f p X Y t D
  by_cases h : ∃ U : Linkage (steps f p) t, U.starts ⊆ X ∧ U.ends ⊆ Y
  · obtain ⟨U,a,b⟩ := h
    choose R l r sub using fun i ↦ liftSimple (U.paths i)
    exact Or.inl ⟨R,fun i ↦ ⟨_,a (mem_image_of_mem _ (mem_univ i)),_,
      b (mem_image_of_mem _ (mem_univ i)),l i,r i⟩,
      fun i j ne x m n ↦ U.disjoint ne (sub _ _ m) (sub _ _ n)⟩
  right
  rw [menger (steps f p) X Y t] at h
  push Not at h
  obtain ⟨Z,s,no⟩ := h
  refine ⟨Z,s,?_⟩
  rintro Q ⟨x,hx,y,hy,l,r⟩
  by_contra! miss
  have q := ofWalk Q.toDirWalk
  change fromTo D Q.start Q.finish Q.verts at q
  rw [l,r] at q
  exact no x hx y hy (avoid (down q).1 (fun z m n ↦ miss z n (in_node.mpr m)))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
