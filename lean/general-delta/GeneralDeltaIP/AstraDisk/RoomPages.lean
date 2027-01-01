import GeneralDeltaIP.AstraDisk.Rooms

/-! # The actual side of each curve supplies the binary page coloring -/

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

variable [Fintype E]

lemma Layout.different (h : Layout a b H v u J U p l r q f A)
    (t : Round a b H J U D y e) (i : H) :
    inside D (f (l i)) ≠ inside D (f (r i)) ↔ i ∈ range e := by
  obtain ⟨W,s,_⟩ := t.sides
  have sub := (h.map.sub e).trans h.sub
  by_cases k : i ∈ range e
  · have diff := inside.on h.poly (h.map.poly e) t.circle s sub ((h.map.mid e i).mpr k)
      (h.two i) (h.edge i)
    exact iff_of_true (by intro eq; rw [eq,doubleZero] at diff; exact zero_ne_one diff) k
  have eq := inside.off s sub (mt (h.map.mid e i).mp k) (h.edge i)
  exact iff_of_false (not_not.mpr (add_right_cancel (eq.trans (doubleZero _).symm))) k

lemma Layout.matches (h : Layout a b H v u J U p l r q f A)
    (t : Round a b H J U D y e) {i : H} (off : i ∉ range e) :
    (u i : Sphere) ∈ D ↔ inside D (f (l i)) = 1 := by
  obtain ⟨W,s,_⟩ := t.sides
  have m : f (l i) ∈ sides A (u i) := (h.edge i).ge (.inl rfl)
  constructor
  · intro k
    obtain ⟨x,a,b⟩ := near_side m s.1 k
    exact inside.yes s.region ((h.map.sub e).trans h.sub) m a b
  intro eq
  have no : (u i : Sphere) ∈ (OnePoint.some '' circleSet J e)ᶜ :=
    fun k ↦ off ((h.map.mid e i).mp (OnePoint.coe_injective.mem_set_image.mp k))
  refine (s.cover.ge no).resolve_right ?_
  intro k
  obtain ⟨x,a,b⟩ := near_side m s.2.1 k
  exact one_ne_zero (eq.symm.trans (inside.no s.apart a b))

lemma Layout.color (h : Layout a b H v u J U p l r q f A)
    (t : Round a b H J U D y e) :
    Carve.Color l r H q (Subtype.val ∘ e) (inside D ∘ f) := by
  obtain ⟨W,s,inc⟩ := t.sides
  constructor
  · funext i
    obtain ⟨z,hz,m⟩ := h.gap i
    exact inside.no s.apart m (inc (subset_closure hz))
  intro i hi
  have eq : (⟨i,hi⟩ : H) ∈ range e ↔ i ∈ range (Subtype.val ∘ e) :=
    ⟨fun ⟨j,d⟩ ↦ ⟨j,congrArg Subtype.val d⟩,fun ⟨j,d⟩ ↦ ⟨j,Subtype.ext d⟩⟩
  exact (h.different t ⟨i,hi⟩).trans eq

lemma Layout.page (h : Layout a b H v u J U p l r q f A)
    (t : Round a b H J U D y e) :
    Carve.Page a b H p l r q y (Subtype.val ∘ e) (inside D ∘ f) (room v D) := by
  obtain ⟨W,s,inc⟩ := t.sides
  have outer (i) : (v (p i) : Sphere) ∈ W := inc (frontier_subset_closure (h.map.rim.onRim i))
  refine ⟨t.row,disjoint_left.mpr ?_,h.color t,⟨disjoint_left.mpr ?_,?_⟩,disjoint_left.mpr ?_⟩
  · rintro _ ⟨i,rfl⟩ m
    exact s.symm.region.2.1 (outer i) (mem_image_of_mem _ ((h.map.vertex t _).mpr m))
  · intro z m l
    exact s.region.2.1 m (mem_image_of_mem _ ((h.map.vertex t _).mpr l))
  · intro x off i hi g
    obtain ⟨no,eq⟩ := h.map.incident t (i := ⟨i,hi⟩) off g
    exact ⟨eq.trans (h.matches t no),not_not.mp (mt (h.different t ⟨i,hi⟩).mp no)⟩
  rintro _ ⟨i,rfl⟩ m
  exact disjoint_left.mp s.apart m (outer i)

lemma Layout.shade (h : Layout a b H v u J U p l r q f A)
    (t : Round a b H J U D y e) :
    inShade J D = Tiers.inside l r H (inside D ∘ f) (Subtype.val ∘ e) := by
  obtain ⟨W,s,_⟩ := t.sides
  apply Subset.antisymm
  · rintro _ ⟨i,m,rfl⟩
    by_cases k : i ∈ range e
    · obtain ⟨j,rfl⟩ := k
      exact .inr ⟨j,rfl⟩
    have hit := m (mem_image_of_mem _ (show u i ∈ strand J i from
      .inl (Arm.right (h.map.pic.sketch.edge (i,false)).2)))
    rw [t.circle.closure s.region] at hit
    have one := (h.matches t k).mp (hit.resolve_right (fun m ↦
      k ((h.map.mid e i).mp (OnePoint.coe_injective.mem_set_image.mp m))))
    exact .inl ⟨i.property,one,(not_not.mp (mt (h.different t _).mp k)).symm.trans one⟩
  have incl (i) (k : i ∈ range e) : i.val ∈ inShade J D := by
    refine ⟨i,?_,rfl⟩
    intro z m
    rw [t.circle.closure s.region]
    exact .inr (image_mono (subset_iUnion₂_of_subset i k Subset.rfl) m)
  rintro i (⟨hi,m,_⟩|⟨j,rfl⟩)
  · by_cases k : (⟨i,hi⟩ : H) ∈ range e
    · exact incl _ k
    exact ⟨⟨i,hi⟩,h.map.closedStrand t.circle s k ((h.matches t k).mpr m),rfl⟩
  exact incl _ (mem_range_self j)

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
