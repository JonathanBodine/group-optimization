import GeneralDeltaIP.AstraDisk.TwoCaps

/-! # Disjoint vertex sets give disjoint embedded traces -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V F : Type} {m n k : ℕ} {a b : E → V}
    {v : V → Plane} {p : Fin (m+1) → V} {y : Fin (n+1) → V}
    {u : E → Plane} {J : E × Bool → Set Plane} {U W : Set Sphere}
    {l r : E → F} {q : Fin (m+1) → F} {d : Fin (n+1) → F}
    {A : Set Plane} {f : F → Set Plane}

open Relations WallGraph Traversal
variable {C D H : Set Sphere} {X Z : Set V} {R : Fin k → Set V}

lemma Picture.touches (h : Picture a b v u J) {e i z}
    (m : v z ∈ J (e,i)) : z = a e ∨ z = b e := by
  rcases (h.sketch.vertices _).le ⟨.inl (mem_range_self _),m⟩ with eq|eq
  · cases i
    · exact .inl (h.vertex eq)
    exact .inr (h.vertex eq)
  exact (disjoint_left.mp h.fresh (mem_range_self _) ⟨_,(mem_singleton_iff.mp eq).symm⟩).elim

lemma Picture.atVertex (h : Picture a b v u J) {x}
    (m : (v x : Sphere) ∈ traceOn a b v J X) : x ∈ X := by
  rcases OnePoint.coe_injective.mem_set_image.mp m with l|l
  · exact h.vertex.mem_set_image.mp l
  obtain ⟨e,⟨g,d⟩,l⟩ := mem_iUnion₂.mp l
  rcases l with l|l <;> rcases h.touches l with rfl|rfl <;> assumption

lemma Picture.atMidpoint (h : Picture a b v u J) {e}
    (m : (u e : Sphere) ∈ traceOn a b v J X) : a e ∈ X ∧ b e ∈ X := by
  rcases OnePoint.coe_injective.mem_set_image.mp m with l|l
  · exact (disjoint_left.mp h.fresh (image_subset_range _ _ l) (mem_range_self _)).elim
  obtain ⟨f,g,l⟩ := mem_iUnion₂.mp l
  have eq : f = e := l.elim (fun z ↦ Bisected.only h.sketch h.priv z)
    (fun z ↦ Bisected.only h.sketch h.priv z)
  exact eq ▸ g

lemma Picture.away (h : Picture a b v u J) {e} (ha : a e ∉ X) (hb : b e ∉ X) (i : Bool) :
    OnePoint.some '' J (e,i) ⊆ (traceOn a b v J X)ᶜ := by
  rintro _ ⟨z,m,rfl⟩ hit
  by_cases w : z ∈ range v ∪ range u
  · rcases w with ⟨x,rfl⟩|⟨f,rfl⟩
    · rcases h.touches m with rfl|rfl
      · exact ha (h.atVertex hit)
      exact hb (h.atVertex hit)
    have eq : e = f := Bisected.only h.sketch h.priv m
    exact ha (eq.symm ▸ (h.atMidpoint hit).1)
  rcases OnePoint.coe_injective.mem_set_image.mp hit with l|l
  · exact w (.inl (image_subset_range _ _ l))
  obtain ⟨f,g,l⟩ := mem_iUnion₂.mp l
  have eq : e = f := l.elim
    (fun r ↦ congrArg Prod.fst (h.sketch.unique ⟨m,w⟩ r))
    (fun r ↦ congrArg Prod.fst (h.sketch.unique ⟨m,w⟩ r))
  exact ha (eq.symm ▸ (show a f ∈ X ∧ _ from g).1)

lemma Picture.stays (h : Picture a b v u J) (reg : Region Cᶜ D)
    (sub : C ⊆ traceOn a b v J X) {e} (ha : a e ∉ X) (hb : b e ∉ X) :
    (v (a e) : Sphere) ∈ D ↔ (v (b e) : Sphere) ∈ D := by
  have go (i) (m : (firstEnd (v ∘ a) (v ∘ b) (e,i) : Sphere) ∈ D) : (u e : Sphere) ∈ D :=
    reg.include (Arc.connected (h.sketch.edge (e,i)).2) ((h.away ha hb i).trans (compl_subset_compl.mpr sub))
      ⟨_,m,Arc.left (h.sketch.edge (e,i)).2⟩ (Arc.right (h.sketch.edge (e,i)).2)
  have back (i) (m : (u e : Sphere) ∈ D) : (firstEnd (v ∘ a) (v ∘ b) (e,i) : Sphere) ∈ D :=
    reg.include (Arc.connected (h.sketch.edge (e,i)).2) ((h.away ha hb i).trans (compl_subset_compl.mpr sub))
      ⟨_,m,Arc.right (h.sketch.edge (e,i)).2⟩ (Arc.left (h.sketch.edge (e,i)).2)
  exact ⟨fun m ↦ back true (go false m),fun m ↦ back false (go true m)⟩

lemma trace_ink (a b : E → V) (v : V → Plane) (u : E → Plane)
    (J : E × Bool → Set Plane) (X : Set V) : traceOn a b v J X ⊆ OnePoint.some '' ink v u J := by
  apply image_mono
  rintro z (m|m)
  · exact .inl (.inl (image_subset_range _ _ m))
  obtain ⟨e,_,m|m⟩ := mem_iUnion₂.mp m
  · exact .inr (mem_iUnion.mpr ⟨_,m⟩)
  exact .inr (mem_iUnion.mpr ⟨_,m⟩)

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
