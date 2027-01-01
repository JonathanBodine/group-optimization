import GeneralDeltaIP.AstraDisk.Cutoff

/-! # The retained tails and the terminal contacts -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J K T : E → Set Plane} {W P : Set Plane}
    {x y z d : Plane} {S B : Set E} {U V N : Set Sphere} {s : E → Plane}

def debris (W : Set Plane) (x : Plane) (T : E → Set Plane) :=
  (W \ {x}) ∪ ⋃ i, T i

namespace Cutoff

variable (h : Cutoff a b J W P x y U N s T)
include h

lemma sub (i : E) : T i ⊆ J i := by
  by_cases e : a i = x
  · exact (h.moved i e).sub
  exact (h.fixed i e).2.2.le

lemma cover (i : E) : J i ⊆ shade U ∪ T i := by
  by_cases e : a i = x
  · exact (h.moved i e).cover
  rw [(h.fixed i e).2.2]
  exact subset_union_right

lemma tail (i : E) : PolySet (T i) ∧ Arm (s i) (b i) (T i) := by
  by_cases e : a i = x
  · exact ⟨(h.moved i e).tail,(h.moved i e).arc⟩
  rw [(h.fixed i e).2.2,(h.fixed i e).2.1]
  exact h.source.graph.edge i

lemma contact (i : E) (e : a i = x) : s i ∈ J i \ W := by
  have t := h.moved i e
  refine ⟨t.tip,?_⟩
  intro m
  have eq : s i = x := h.empty ⟨lip_sub t.point,m⟩
  exact h.dom.2.2.2.1 h.center (eq ▸ t.point)

lemma unique (i j : E) (e : a i = x) (m : s i ∈ J j) : i = j :=
  h.source.graph.unique (h.contact i e) m

lemma notX (i : E) : x ∉ T i := by
  intro m
  have e := (h.source.atX i).mp (h.sub i m)
  have eq : x = s i := (h.moved i e).meet.le ⟨m,subset_closure h.center⟩
  exact (h.contact i e).2 (eq ▸ h.source.left)

lemma trimHit (i : E) (e : a i = x) : T i ∩ W = {b i} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨Arm.right (h.tail i).2,h.source.graph.last i⟩)
  rintro z ⟨m,hz⟩
  rcases (h.source.graph.vertices i).le ⟨hz,h.sub i m⟩ with n|n
  · exact (h.notX i ((n.trans e) ▸ m)).elim
  exact n

lemma debrisPoly [Finite E] : PolySet (debris W x T) := by
  apply PolySet.union (PolySet.finite h.source.graph.finite.sdiff)
  simpa using PolySet.biUnion (f := T) (finite_univ (α := E)) (fun i _ ↦ (h.tail i).1)

lemma onlyY : P ∩ debris W x T ⊆ {y} := by
  rintro z ⟨hp,hz|m⟩
  · exact (h.source.vertices.le ⟨hp,hz.1⟩).resolve_left hz.2
  obtain ⟨i,hi⟩ := mem_iUnion.mp m
  have w := h.source.joint i ⟨hp,h.sub i hi⟩
  exact (h.source.vertices.le ⟨hp,w⟩).resolve_left fun e ↦ h.notX i (e ▸ hi)

lemma rimHits : shade U ∩ debris W x T ⊆ lip U := by
  rintro z ⟨u,hz|m⟩
  · exact (hz.2 (h.empty ⟨u,hz.1⟩)).elim
  obtain ⟨i,hi⟩ := mem_iUnion.mp m
  by_cases e : a i = x
  · have t := h.moved i e
    exact (mem_singleton_iff.mp (t.meet.le ⟨hi,u⟩)).symm ▸ t.point
  exact (Set.disjoint_left.mp (h.fixed i e).1 (h.sub i hi) u).elim

end Cutoff

end GroupOptimization.GeneralDeltaIP.Astra.Disk
