import GeneralDeltaIP.AstraDisk.RoomLayout
import GeneralDeltaIP.AstraDisk.Traces

/-! # Cycles, their traces, and the vertices and midpoints they contain -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V F : Type} {m n k : ℕ} {a b : E → V}
    {H : Set E} {v : V → Plane} {u : H → Plane} {J : H × Bool → Set Plane}
    {U D W : Set Sphere} {p : Fin (m+1) → V} {y : Fin (n+1) → V}
    {e : Fin (n+1) → H} {X : Set V}
    {l r : E → F} {q : Fin (m+1) → F} {f : F → Set Plane} {A : Set Plane}

lemma BorderMap.poly (h : BorderMap a b H v u J U p) (e : Fin (n+1) → H) :
    PolySet (circleSet J e) :=
  PolySet.biUnion (finite_range e) (fun i _ ↦
    PolySet.union (h.pic.sketch.edge (i,false)).1 (h.pic.sketch.edge (i,true)).1)

lemma BorderMap.sub (h : BorderMap a b H v u J U p) (e : Fin (n+1) → H) :
    circleSet J e ⊆ ink v u J := by
  intro z m
  obtain ⟨_,_,l|l⟩ := mem_iUnion₂.mp m <;> exact h.pic.sketch.sub _ l

lemma BorderMap.touch (h : BorderMap a b H v u J U p)
    (t : Round a b H J U D y e) (i) : v (y i) ∈ circleSet J e := by
  refine mem_iUnion₂.mpr ⟨_,mem_range_self i,?_⟩
  rcases t.row.join i with ⟨eq,_⟩|⟨_,eq⟩
  · rw [← eq]
    exact .inl (Arm.left (h.pic.sketch.edge (e i,false)).2)
  rw [← eq]
  exact .inr (Arm.left (h.pic.sketch.edge (e i,true)).2)

lemma BorderMap.vertex (h : BorderMap a b H v u J U p)
    (t : Round a b H J U D y e) (x) : v x ∈ circleSet J e ↔ x ∈ range y := by
  refine ⟨?_,by rintro ⟨i,rfl⟩; exact h.touch t i⟩
  intro m
  obtain ⟨_,⟨i,rfl⟩,l⟩ := mem_iUnion₂.mp m
  have h' : x = (a ∘ (Subtype.val ∘ e)) i ∨ x = (b ∘ (Subtype.val ∘ e)) i :=
    l.elim (fun z ↦ h.pic.touches z) (fun z ↦ h.pic.touches z)
  rcases t.row.join i with ⟨k,l⟩|⟨k,l⟩ <;> rcases h' with d|d
  · exact ⟨_,k.symm.trans d.symm⟩
  · exact ⟨_,l.symm.trans d.symm⟩
  · exact ⟨_,k.symm.trans d.symm⟩
  exact ⟨_,l.symm.trans d.symm⟩

lemma BorderMap.mid (h : BorderMap a b H v u J U p)
    (e : Fin (n+1) → H) (i) : u i ∈ circleSet J e ↔ i ∈ range e := by
  constructor
  · intro m
    obtain ⟨j,k,l⟩ := mem_iUnion₂.mp m
    have eq : j = i := l.elim (fun z ↦ Bisected.only h.pic.sketch h.pic.priv z)
      (fun z ↦ Bisected.only h.pic.sketch h.pic.priv z)
    exact eq ▸ k
  exact fun m ↦ mem_iUnion₂.mpr ⟨_,m,.inl (Arm.right (h.pic.sketch.edge (i,false)).2)⟩

lemma BorderMap.halfOff (h : BorderMap a b H v u J U p)
    {i} (off : i ∉ range e) (k : Bool) :
    OnePoint.some '' J (i,k) \
      {(firstEnd (v ∘ a ∘ Subtype.val) (v ∘ b ∘ Subtype.val) (i,k) : Sphere),(u i : Sphere)}
       ⊆ (OnePoint.some '' circleSet J e)ᶜ := by
  rintro _ ⟨⟨z,m,rfl⟩,l⟩ h'
  have z' : z ∈ J (i,k) \ (range v ∪ range u) := by
    rw [h.pic.sketch.trace]
    refine ⟨m,?_⟩
    rintro (eq|eq)
    · exact l (.inl (congrArg OnePoint.some eq))
    exact l (.inr (congrArg OnePoint.some (mem_singleton_iff.mp eq)))
  obtain ⟨j,g,d⟩ := mem_iUnion₂.mp (OnePoint.coe_injective.mem_set_image.mp h')
  have eq : i = j := d.elim
    (fun r ↦ congrArg Prod.fst (h.pic.sketch.unique z' r))
    (fun r ↦ congrArg Prod.fst (h.pic.sketch.unique z' r))
  exact off (eq.symm ▸ g)

lemma BorderMap.closedHalf (h : BorderMap a b H v u J U p)
    (j : Jordan (OnePoint.some '' circleSet J e)) (s : Splits (OnePoint.some '' circleSet J e)ᶜ D W)
    {i} (off : i ∉ range e)
    (m : (u i : Sphere) ∈ D) (k : Bool) :
    OnePoint.some '' J (i,k) ⊆ closure D := by
  obtain ⟨c,cl⟩ := Arc.remove (h.pic.sketch.edge (i,k)).2
  rcases s.determine c.2 (h.halfOff off k) with incl|incl
  · exact cl.ge.trans (closure_mono incl)
  have hit := closure_mono incl (cl.ge (Arc.right (h.pic.sketch.edge (i,k)).2))
  rw [j.closure s.symm.region] at hit
  exact (hit.elim (fun p ↦ disjoint_left.mp s.apart m p) (s.region.2.1 m)).elim

lemma BorderMap.closedStrand (h : BorderMap a b H v u J U p)
    (j : Jordan (OnePoint.some '' circleSet J e)) (s : Splits (OnePoint.some '' circleSet J e)ᶜ D W)
    {i} (off : i ∉ range e) (m : (u i : Sphere) ∈ D) :
    OnePoint.some '' strand J i ⊆ closure D := by
  rw [strand,image_union]
  exact union_subset (h.closedHalf j s off m false) (h.closedHalf j s off m true)

lemma BorderMap.incident (h : BorderMap a b H v u J U p)
    (t : Round a b H J U D y e) {i : H} {x} (off : x ∉ range y)
    (l : Angular.incident a b x i.val) : i ∉ range e ∧
      ((v x : Sphere) ∈ D ↔ (u i : Sphere) ∈ D) := by
  have m : v x ∈ strand J i := by
    rcases l with rfl|rfl
    · exact .inl (Arm.left (h.pic.sketch.edge (i,false)).2)
    exact .inr (Arm.left (h.pic.sketch.edge (i,true)).2)
  have n : (v x : Sphere) ∉ OnePoint.some '' circleSet J e :=
    fun r ↦ off ((h.vertex t x).mp (OnePoint.coe_injective.mem_set_image.mp r))
  have k : i ∉ range e := fun r ↦ n ⟨_,mem_iUnion₂.mpr ⟨i,r,m⟩,rfl⟩
  obtain ⟨W,s,_⟩ := t.sides
  have hit := mem_image_of_mem (OnePoint.some : Plane → Sphere) m
  refine ⟨k,?_,?_⟩
  · intro u'
    have miss : (u i : Sphere) ∈ (OnePoint.some '' circleSet J e)ᶜ :=
      fun r ↦ k ((h.mid e i).mp (OnePoint.coe_injective.mem_set_image.mp r))
    refine (s.cover.ge miss).resolve_right ?_
    intro w'
    have hx := h.closedStrand t.circle s.symm k w' hit
    rw [t.circle.closure s.symm.region] at hx
    exact disjoint_left.mp s.apart u' (hx.resolve_right n)
  intro u'
  have hx := h.closedStrand t.circle s k u' hit
  rw [t.circle.closure s.region] at hx
  exact hx.resolve_right n

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
