import GeneralDeltaIP.AstraDisk.Crown

/-! # Subdivision drawing enlarged by all spokes -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V B : Type} {n : B → ℕ} {a b : E → V}
    {v : V → Plane} {p : Gleams n → V} {c : B → Plane}
    {u : E → Plane} {J : E × Bool → Set Plane} {U : B → Set Sphere}
    {Y : Gleams n → Set Plane} {L R : Extended E n → Set Plane} {z : Plane}

def start (a b : E → V) (v : V → Plane) (c : B → Plane) : Extended E n → Plane :=
  Sum.elim (firstEnd (v ∘ a) (v ∘ b)) (c ∘ Sigma.fst)

def finish (u : E → Plane) (v : V → Plane) (p : Gleams n → V) : Extended E n → Plane :=
  Sum.elim (u ∘ Prod.fst) (v ∘ p)

def nodes (v : V → Plane) (u : E → Plane) (c : B → Plane) :=
  range v ∪ range u ∪ range c

def arcs (J : E × Bool → Set Plane) (Y : Gleams n → Set Plane) := Sum.elim J Y

def full (v : V → Plane) (u : E → Plane) (c : B → Plane)
    (J : E × Bool → Set Plane) (Y : Gleams n → Set Plane) :=
  drawn (arcs J Y) (nodes v u c)

lemma Crown.pointOn (h : Crown a b v u J U p c Y) (i) : c i.1 ∈ Y i ∧ v (p i) ∈ Y i :=
  ⟨Arm.left ((h.wheel i.1).arc i.2).2,Arm.right ((h.wheel i.1).arc i.2).2⟩

lemma Crown.draw [Finite B] (h : Crown a b v u J U p c Y) :
    Drawing (start a b v c) (finish u v p) (arcs J Y) (nodes v u c) := by
  have hit (e i) : J e ∩ Y i ⊆ nodes v u c := by
    rintro z ⟨m,l⟩
    exact .inl (.inl ⟨p i,(h.hit i l (h.sketch.sub _ m)).symm⟩)
  refine ⟨h.sketch.finite.union (finite_range _),?_,?_,?_⟩
  · rintro (e|i)
    · exact h.sketch.edge e
    exact (h.wheel i.1).arc i.2
  · rintro (e|i)
    · refine Subset.antisymm ?_ ((h.sketch.vertices e).ge.trans
        ?_)
      · rintro z ⟨m|⟨s,rfl⟩,l⟩
        · exact (h.sketch.vertices e).le ⟨m,l⟩
        exact (h.off s (h.sketch.sub e l)).elim
      exact inter_subset_inter (subset_union_left) Subset.rfl
    refine Subset.antisymm ?_ (insert_subset ⟨.inr (mem_range_self _),(h.pointOn i).1⟩
      (singleton_subset_iff.mpr ⟨.inl (.inl (mem_range_self _)),(h.pointOn i).2⟩))
    rintro z ⟨m|⟨s,rfl⟩,l⟩
    · exact .inr (h.hit i l (.inl m))
    exact .inl (congrArg c (h.same (subset_closure (h.wheel s).pole) (h.sub i l)))
  rintro (e|i) (f|j) ne
  · exact (h.sketch.meet e f (fun r ↦ ne (congrArg Sum.inl r))).trans subset_union_left
  · exact hit e j
  · exact fun _ m ↦ hit f i (And.symm m)
  exact fun _ m ↦ .inr ⟨i.1,(h.cross (fun r ↦ ne (congrArg Sum.inr r)) m.1 m.2).symm⟩

lemma inkSub : ink v u J ⊆ full v u c J Y := by
  rintro z (m|m)
  · exact .inl (.inl m)
  obtain ⟨e,l⟩ := mem_iUnion.mp m
  exact .inr (mem_iUnion.mpr ⟨.inl e,l⟩)

lemma Crown.meet (h : Crown a b v u J U p c Y) (s : B) (z : Plane)
    (m : z ∈ finitePart (U s)) :
    z ∈ full v u c J Y ↔ ∃ i, z ∈ Y ⟨s,i⟩ := by
  have off : z ∉ ink v u J := fun l ↦ disjoint_left.mp (h.enclosed s) (mem_image_of_mem _ l) m
  refine ⟨?_,fun ⟨i,l⟩ ↦ .inr (mem_iUnion.mpr ⟨.inr ⟨s,i⟩,l⟩)⟩
  rintro ((l|⟨t,rfl⟩)|l)
  · exact (off (.inl l)).elim
  · have eq := h.same (subset_closure m) (subset_closure (h.wheel t).pole)
    subst t
    exact ⟨0,(h.pointOn ⟨s,0⟩).1⟩
  obtain ⟨e|⟨t,j⟩,l⟩ := mem_iUnion.mp l
  · exact (off (h.sketch.sub e l)).elim
  have eq : s = t := h.same (subset_closure m) (h.sub ⟨t,j⟩ l)
  subst t
  exact ⟨j,l⟩

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
