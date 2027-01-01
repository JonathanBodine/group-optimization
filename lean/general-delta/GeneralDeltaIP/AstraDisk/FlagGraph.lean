import GeneralDeltaIP.AstraDisk.VillageFlat
import GeneralDeltaIP.AstraDisk.CapDisk
import GeneralDeltaIP.CarveRestrict.Results

/-! # The connected incidence graph on exactly the flap and node indices -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph Paper.S3
open scoped Classical

namespace Village

variable {E V : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V} {t : E → Set V}
    {C U : Set Sphere} {v : Flap.Node V → Sphere} {J : Flag H t → Set Sphere}
    {X Y : Set V} {i j : Flag H t}
open Book
open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

def point (p : Fin 4 → V) : Fin 4 → Flap.Node V := Sum.inl ∘ p

abbrev Wire (H : Set E) (t : E → Set V) := Flag H t ⊕ Fin 4
def left (p : Fin 4 → V) : Wire H t → Flap.Node V := first src (point p)
def right (p : Fin 4 → V) : Wire H t → Flap.Node V := last dst (point p)

lemma first_mem (i : Flag H t) : src i ∈ population H t :=
  .inr ⟨_,i.property.1,rfl⟩

lemma second_mem (i : Flag H t) : dst i ∈ population H t :=
  .inl ⟨_,node_of_mem i.property.1 i.property.2,rfl⟩

lemma points_mem (d : Divides a b H (range p) t) (i) : point p i ∈ population H t :=
  .inl ⟨_,d.corners_nodes (mem_range_self i),rfl⟩

lemma joined_flags (d : Divides a b H (range p) t) :
    population H t = active (left p : Wire H t → Flap.Node V) (right p) := by
  apply Subset.antisymm
  · rintro _ (⟨x,m,rfl⟩|⟨S,m,rfl⟩)
    · obtain ⟨S,l,k⟩ := mem_iUnion₂.mp m
      exact .inr ⟨.inl ⟨(S,x),l,k⟩,rfl⟩
    obtain ⟨x,l⟩ := d.has_node m
    exact .inl ⟨.inl ⟨(S,x),m,l⟩,rfl⟩
  rintro _ (⟨i|i,rfl⟩|⟨i|i,rfl⟩)
  · exact first_mem i
  · exact points_mem d i
  · exact second_mem i
  exact points_mem d (finRotate _ i)

lemma connected_flags (d : Divides a b H (range p) t) :
    Tied (left p : Wire H t → Flap.Node V) (right p) univ (population H t) := by
  intro f flat x l y r
  have step (S) (m : S ∈ t '' H) (u) (k : u ∈ S) : f (.inr S) = f (.inl u) := by
    let i : Flag H t := ⟨(S,u),m,k⟩
    exact flat _ (first_mem i) _ (second_mem i) ⟨.inl i,trivial,.inl ⟨rfl,rfl⟩⟩
  have same (x) (m : x ∈ nodes H t) : f (.inl x) = f (.inl (p 0)) := by
    refine (projectionsAndHulls d).2.1 (f ∘ Sum.inl) ?_ x m _ (d.corners_nodes (mem_range_self 0))
    rintro x _ y _ ⟨S,j,h,k,_⟩
    exact (step S j x h).symm.trans (step _ j _ k)
  have all (z) (m : z ∈ population H t) : f z = f (.inl (p 0)) := by
    rcases m with ⟨x,h,rfl⟩|⟨S,h,rfl⟩
    · exact same x h
    obtain ⟨w,k⟩ := d.has_node h
    exact (step _ h _ k).trans (same _ (node_of_mem h k))
  exact (all x l).trans (all y r).symm

lemma restrict_flags [Fintype V] (h : Flap.Disk p (t '' H)) :
    Faces.Disk (src (H := H) (t := t)) dst univ (point p) := by
  obtain ⟨L,k,f⟩ := h
  refine Carve.relabel f ?_
  intro i _
  exact .inr ⟨.inr i.val,k _ i.property.1 _ i.property.2,.inl ⟨rfl,rfl⟩⟩

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
