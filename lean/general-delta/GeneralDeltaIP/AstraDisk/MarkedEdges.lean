import GeneralDeltaIP.AstraDisk.EdgeAnchor

/-! # Stars at the vertices of the polygonal drawing -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

variable {e v : ℕ} {a b : Fin e → Fin v} {p : Fin v → Plane} {J A B : Fin e → Set Plane}
    {m d : Fin e → Plane} {i j : Fin e × Bool} {u w : Fin v} {x : Plane}

def piece (A B : Fin e → Set Plane) (i : Fin e × Bool) := if i.2 then B i.1 else A i.1

def shoot (d : Fin e → Plane) (i : Fin e × Bool) := if i.2 then -d i.1 else d i.1

def firstEnd (a b : Fin e → Fin v) (i : Fin e × Bool) := if i.2 then b i.1 else a i.1

def star (p : Fin v → Plane) (a b : Fin e → Fin v) (A B : Fin e → Set Plane) (u : Fin v) :=
  {p u} ∪ ⋃ i ∈ {i | firstEnd a b i = u}, piece A B i

structure Pins (a b : Fin e → Fin v) (p : Fin v → Plane) (J : Fin e → Set Plane)
    (m d : Fin e → Plane) (A B : Fin e → Set Plane) : Prop where
  inj : Injective p
  graph : Drawing (p ∘ a) (p ∘ b) J (range p)
  split : ∀ j, SplitAt (p (a j)) (p (b j)) (J j) (m j) (d j) (A j) (B j)

namespace Pins
variable (g : Pins a b p J m d A B)
include g

lemma off (j : Fin e) : m j ∈ J j \ range p := by
  rw [g.graph.trace]
  exact (g.split j).point

lemma injMark : Injective m := fun i j eq ↦
  g.graph.unique (g.off i) (eq.symm ▸ (g.off j).1)

lemma ne (j) : a j ≠ b j :=
  fun h ↦ Arm.ne (g.graph.edge j).2 (congrArg p h)

lemma side (i) : piece A B i ⊆ J i.1 ∧ Arm (p (firstEnd a b i)) (m i.1) (piece A B i) ∧
    PolySet (piece A B i) ∧ directions (piece A B i) (m i.1) = {shoot d i} := by
  rcases i with ⟨u,_|_⟩
  · have k := g.split u
    exact ⟨subset_union_left.trans k.union.le,k.left,k.polyL,k.dirL⟩
  have k := g.split u
  exact ⟨subset_union_right.trans k.union.le,k.right,k.polyR,k.dirR⟩

lemma incident (hx : p u ∈ piece A B i) : firstEnd a b i = u := by
  have k := (g.graph.vertices i.1).le ⟨mem_range_self _,(g.side i).1 hx⟩
  rcases i with ⟨j,_|_⟩ <;> rcases k with eq|eq
  · exact (g.inj eq).symm
  · have c := g.split j
    have hv : p u = p (b j) := eq
    have z : p u = m j := c.meet.le ⟨hx,hv.symm ▸ Arm.left c.right⟩
    exact ((g.off j).2 ⟨u,z⟩).elim
  · have c := g.split j
    have hv : p u = p (a j) := eq
    have z : p u = m j := c.meet.le ⟨hv.symm ▸ Arm.left c.left,hx⟩
    exact ((g.off j).2 ⟨u,z⟩).elim
  exact (g.inj (mem_singleton_iff.mp eq)).symm

lemma vertex (hx : p u ∈ star p a b A B w) : u = w := by
  rcases hx with k|k
  · exact g.inj k
  obtain ⟨i,e,h⟩ := mem_iUnion₂.mp k
  exact (g.incident h).symm.trans e

lemma different (hx : x ∈ star p a b A B u) (hy : x ∈ star p a b A B w)
    (ne : u ≠ w) : x ∈ range m := by
  have off : x ∉ range p := by
    rintro ⟨z,rfl⟩
    exact ne ((g.vertex hx).symm.trans (g.vertex hy))
  obtain ⟨i,v,h⟩ := mem_iUnion₂.mp (hx.resolve_left (fun e ↦ off ⟨u,(mem_singleton_iff.mp e).symm⟩))
  obtain ⟨j,k,l⟩ := mem_iUnion₂.mp (hy.resolve_left (fun e ↦ off ⟨w,(mem_singleton_iff.mp e).symm⟩))
  have eq := g.graph.unique ⟨(g.side i).1 h,off⟩ ((g.side j).1 l)
  have n : i ≠ j := by
    rintro rfl
    exact ne ((show firstEnd a b i = u from v).symm.trans k)
  rcases i with ⟨s,_|_⟩ <;> rcases j with ⟨t,_|_⟩ <;> change s = t at eq <;> subst t
  · exact (n rfl).elim
  · exact ⟨s,(show x = m s from (g.split s).meet.le ⟨h,l⟩).symm⟩
  · exact ⟨s,(show x = m s from (g.split s).meet.le ⟨l,h⟩).symm⟩
  exact (n rfl).elim

end Pins

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
