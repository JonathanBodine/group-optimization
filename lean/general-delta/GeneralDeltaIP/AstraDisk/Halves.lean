import GeneralDeltaIP.AstraDisk.SplitEdge

/-! # Restricting to live half-edges and extending the drawing -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E I : Type} {a b m : E → Plane} {J K : E × Bool → Set Plane}
    {H B F : Set E} {e f : E} {W : Set Plane} {S : I → Set E} {N : Set Sphere}

abbrev Halves (H : Set E) := {i : E × Bool // i.1 ∈ H}

def parts (H B : Set E) : Set (Halves H) := {i | i.val.1 ∈ B}

def halves (H : Set E) (J : E × Bool → Set Plane) : Halves H → Set Plane := J ∘ Subtype.val

def startHalf (a b : E → Plane) (H : Set E) : Halves H → Plane :=
  firstEnd a b ∘ Subtype.val

def endHalf (m : E → Plane) (H : Set E) : Halves H → Plane := fun i ↦ m i.val.1

def restore (H : Set E) (J : E × Bool → Set Plane) (K : Halves H → Set Plane) :=
  fun (i : E × Bool) ↦ if h : i.1 ∈ H then K ⟨i,h⟩ else J i

lemma restore.live {L : Halves H → Set Plane} (i : E × Bool) (h : i.1 ∈ H) :
    restore H J L i = L ⟨i,h⟩ := dite_eq_left h

lemma halves.restore (H : Set E) (J : E × Bool → Set Plane) (L : Halves H → Set Plane) :
    halves H (Disk.restore H J L) = L := funext fun i ↦ Disk.restore.live _ i.property

lemma halves.arcs (sub : B ⊆ H) :
    graphTrace J B = Disk.arcs (halves H J) (parts H B) := by
  ext z
  rw [graphTrace.mem,Disk.arcs.mem]
  constructor
  · rintro ⟨i,m,k⟩
    exact ⟨⟨i,sub m⟩,m,k⟩
  rintro ⟨i,n,k⟩
  exact ⟨i.val,n,k⟩

lemma halves.delete (sub : B ⊆ H) (e : E) :
    graphTrace J (B \ {e}) = Disk.arcs (halves (H \ {e}) J) (parts (H \ {e}) B) := by
  rw [halves.arcs (sdiff_subset_sdiff_left sub)]
  congr 1
  ext i
  exact ⟨fun m ↦ m.1,fun m ↦ ⟨m,i.property.2⟩⟩

lemma halves.insert (sub : B ⊆ H) (mem : e ∈ B) :
    graphTrace J B = edgeTrace J e ∪ Disk.arcs (halves (H \ {e}) J) (parts (H \ {e}) B) := by
  rw [← halves.delete sub]
  refine Subset.antisymm ?_ (union_subset (graphTrace.inc mem) (graphTrace.mono sdiff_subset))
  intro z w
  obtain ⟨f,n,k⟩ := mem_iUnion₂.mp w
  by_cases eq : f = e
  · exact .inl (eq ▸ k)
  exact .inr (graphTrace.inc (F := B \ {e}) (e := f) ⟨n,eq⟩ k)

lemma firstEnd.map (φ : Plane → Plane) (a b : E → Plane) (i : E × Bool) :
    firstEnd (φ ∘ a) (φ ∘ b) i = φ (firstEnd a b i) := by cases i; simp [firstEnd, apply_ite φ]

namespace SplitGraph
variable (g : SplitGraph a b m J H W)
include g

lemma restrict [Finite E] (sub : B ⊆ H) :
    Drawing (startHalf a b B) (endHalf m B) (halves B J) (W ∪ m '' B) := by
  have cut (i : Halves B) {z : Plane} (u : z ∈ J i.val) (w : z ∈ W ∪ m '' H) :
      z ∈ W ∪ m '' B := by
    rcases (g.vertex i.val (sub i.property)).le ⟨u,w⟩ with d|d
    · exact .inl (d.symm ▸ g.ends i.val (sub i.property))
    exact .inr ⟨_,i.property,(mem_singleton_iff.mp d).symm⟩
  refine ⟨g.finite.union ((toFinite _).image _),fun i ↦ g.drawn i.val (sub i.property),?_,?_⟩
  · intro i
    rw [inter_comm]
    refine Subset.antisymm ((inter_subset_inter_right _ (union_subset_union Subset.rfl
      (image_mono sub))).trans (g.vertex i.val (sub i.property)).le) ?_
    intro z w
    have p := (g.vertex i.val (sub i.property)).ge w
    exact ⟨p.1,cut i p.1 p.2⟩
  intro i j ne z hz
  exact cut i hz.1 (g.meet i.val j.val (sub i.property) (sub j.property)
    (Subtype.val_injective.ne ne) hz)

lemma detached [Finite E] (h : e ∈ H) (ne : a e ≠ b e) :
    Extra (startHalf a b (H \ {e})) (endHalf m (H \ {e})) (halves (H \ {e}) J)
      (W ∪ m '' (H \ {e})) (edgeTrace J e) (a e) (b e) := by
  refine ⟨g.restrict sdiff_subset, PolySet.union (g.drawn (e,false) h).1 (g.drawn (e,true) h).1,
    g.path h ne,?_,fun i ↦ (g.crossed h i.val i.property).trans subset_union_left,?_⟩
  · refine Subset.antisymm ?_ (insert_subset ⟨Arm.left (g.path h ne),.inl (g.left h)⟩
      (singleton_subset_iff.mpr ⟨Arm.right (g.path h ne),.inl (g.right h)⟩))
    rintro z ⟨u,w⟩
    rcases g.contacts h u ((union_subset_union Subset.rfl (image_mono sdiff_subset)) w)
        with d|d|d
    · exact .inl d
    · exact .inr d
    have bad : m e ∈ W ∪ m '' (H \ {e}) := (mem_singleton_iff.mp d) ▸ w
    obtain ⟨f,p,q⟩ := bad.resolve_left (g.fresh e h)
    exact (p.2 (g.marks p.1 h q)).elim
  intro i
  have off : endHalf m (H \ {e}) i ∉ W := g.fresh _ i.property.1
  exact ⟨fun eq ↦ off (eq.symm ▸ g.left h),fun eq ↦ off (eq.symm ▸ g.right h)⟩

end SplitGraph

end GroupOptimization.GeneralDeltaIP.Astra.Disk
