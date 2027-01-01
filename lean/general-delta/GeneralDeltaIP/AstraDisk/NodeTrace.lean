import GeneralDeltaChallenges.AstraDiskSquare
import GeneralDeltaIP.AstraDisk.Projection
import GeneralDeltaIP.AstraDisk.PChains
import GeneralDeltaIP.AstraDisk.Detach

/-! # Traces of induced subgraphs in a node drawing -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {t : E → Set V} {C X Y : Set V}
    {p : V → Sphere} {J : V → V → Set Sphere} {m : ℕ} {B : Squares m → Set V}
    {R T : Set (Squares m)} {U W Q : Set Sphere} {s d : Tile m} {i j : Squares m}
    {x y z : V}

lemma neighboring.left (e : neighboring H t x y) : x ∈ nodes H t := by
  obtain ⟨A,h,k,_⟩ := e
  exact node_of_mem h k

lemma neighboring.symm (e : neighboring H t x y) : neighboring H t y x := by
  obtain ⟨A,h,k,l,n⟩ := e
  exact ⟨A,h,l,k,n.symm⟩

lemma neighboring.right (e : neighboring H t x y) : y ∈ nodes H t := e.symm.left

namespace nodeTrace

lemma node (u : x ∈ X) (v : x ∈ nodes H t) : p x ∈ nodeTrace H t p J X :=
  .inl ⟨x,⟨u,v⟩,rfl⟩

lemma edge (e : neighboring H t x y) (u : x ∈ X) (v : y ∈ X) : J x y ⊆ nodeTrace H t p J X :=
  fun _ m ↦ .inr (mem_iUnion₂.mpr ⟨_,u,mem_iUnion₂.mpr ⟨_,v,mem_iUnion.mpr ⟨e,m⟩⟩⟩)

lemma mem {w : Sphere} : w ∈ nodeTrace H t p J X ↔
    (∃ x ∈ X ∩ nodes H t, p x = w) ∨
    (∃ x ∈ X, ∃ y ∈ X, neighboring H t x y ∧ w ∈ J x y) := by
  simp only [nodeTrace,mem_union,mem_image,mem_iUnion,exists_prop]

lemma mono (sub : X ⊆ Y) : nodeTrace H t p J X ⊆ nodeTrace H t p J Y := by
  intro w u
  rcases mem.mp u with ⟨x,h,rfl⟩|⟨x,u,y,v,e,k⟩
  · exact node (sub h.1) h.2
  exact edge e (sub u) (sub v) k

end nodeTrace

namespace NodePicture
variable (g : NodePicture H t p J)
include g

lemma poly [Finite V] (X : Set V) : PTrace (nodeTrace H t p J X) := by
  apply PTrace.union (PTrace.finite (toFinite _) ?_) (PTrace.biUnion (toFinite X) ?_)
  · rintro _ ⟨x,m,rfl⟩
    exact g.point x m.2
  intro u _
  apply PTrace.biUnion (toFinite X)
  intro v _
  by_cases e : neighboring H t u v
  · simpa [e] using (g.edge _ _ e).2
  simp [e,PTrace.empty]

lemma atNode (v : x ∈ nodes H t) (m : p x ∈ nodeTrace H t p J X) : x ∈ X := by
  rcases nodeTrace.mem.mp m with ⟨w,h,k⟩|⟨u,w,z,k,e,l⟩
  · exact g.inject h.2 v k ▸ h.1
  rcases g.endOnly u z e x v l with rfl|rfl <;> assumption

lemma inter : nodeTrace H t p J X ∩ nodeTrace H t p J Y ⊆ nodeTrace H t p J (X ∩ Y) := by
  rintro w ⟨u,v⟩
  by_cases n : w ∈ p '' nodes H t
  · obtain ⟨x,h,rfl⟩ := n
    exact nodeTrace.node ⟨g.atNode h u,g.atNode h v⟩ h
  rcases nodeTrace.mem.mp u with ⟨x,h,e⟩|⟨x,h,y,k,a,l⟩
  · exact (n ⟨_,h.2,e⟩).elim
  rcases nodeTrace.mem.mp v with ⟨z,o,e⟩|⟨z,o,d,q,b,r⟩
  · exact (n ⟨_,o.2,e⟩).elim
  have off : w ∉ ({p x,p y} : Set Sphere) := by
    rintro (eq|eq)
    · exact n ⟨_,a.left,eq.symm⟩
    exact n ⟨_,a.right,(mem_singleton_iff.mp eq).symm⟩
  have sub := (g.apart _ _ a _ _ b ⟨w,⟨l,off⟩,r⟩).le.trans
    (insert_subset o (singleton_subset_iff.mpr q))
  exact nodeTrace.edge (X := X ∩ Y) a ⟨h,sub (.inl rfl)⟩ ⟨k,sub (.inr rfl)⟩ l

lemma disjoint (d : Disjoint X Y) :
    Disjoint (nodeTrace H t p J X) (nodeTrace H t p J Y) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Set.eq_empty_of_subset_empty (g.inter.trans ?_)
  simp [Set.disjoint_iff_inter_eq_empty.mp d,nodeTrace]

end NodePicture

end GroupOptimization.GeneralDeltaIP.Astra.Disk
