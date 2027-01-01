import GeneralDeltaIP.AstraDisk.MarkedEdges

/-! # The local ray of a branch at a marked edge -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

variable {e v : ℕ} {a b : Fin e → Fin v} {p : Fin v → Plane} {J A B : Fin e → Set Plane}
    {m d : Fin e → Plane} {i j : Fin e × Bool} {u w : Fin v} {x : Plane}

lemma star.vertex (u : Fin v) : p u ∈ star p a b A B u := .inl rfl

lemma star.add (h : firstEnd a b i = u) : piece A B i ⊆ star p a b A B u :=
  fun _ m ↦ .inr (mem_iUnion₂.mpr ⟨_,h,m⟩)

namespace Pins
variable (g : Pins a b p J m d A B)
include g

lemma poly (u) : PolySet (star p a b A B u) :=
  PolySet.union (PolySet.finite (finite_singleton _))
    (PolySet.biUnion (toFinite _) (fun i _ ↦ (g.side i).2.2.1))

lemma con (u) : IsConnected (star p a b A B u) := by
  let X := star p a b A B u
  have eq : X = connectedComponentIn X (p u) := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    rintro w (h|h)
    · rw [mem_singleton_iff.mp h]
      exact mem_connectedComponentIn (star.vertex u)
    obtain ⟨i,k,z⟩ := mem_iUnion₂.mp h
    have t := (g.side i).2.1
    have v : p u ∈ piece A B i := (show firstEnd a b i = u from k) ▸ Arm.left t
    exact (armConnected t).2.subset_connectedComponentIn v (star.add k) z
  change IsConnected X
  rw [eq]
  exact isConnected_connectedComponentIn_iff.mpr (star.vertex u)

lemma mark (i : Fin e) (h : m i ∈ star p a b A B u) : u = a i ∨ u = b i := by
  obtain ⟨j,n,w⟩ := mem_iUnion₂.mp
    (h.resolve_left (fun e ↦ (g.off i).2 ⟨u,(mem_singleton_iff.mp e).symm⟩))
  have e := g.graph.unique (g.off i) ((g.side j).1 w)
  subst i
  rcases j with ⟨t,_|_⟩
  · exact .inl (show firstEnd a b (t,false) = u from n).symm
  exact .inr (show firstEnd a b (t,true) = u from n).symm

lemma endMark (i : Fin e × Bool) : m i.1 ∈ star p a b A B (firstEnd a b i) :=
  star.add (i := i) rfl (Arm.right (g.side i).2.1)

lemma direction (i : Fin e × Bool) :
    directions (star p a b A B (firstEnd a b i)) (m i.1) = {shoot d i} := by
  refine Subset.antisymm ?_ ((g.side i).2.2.2.ge.trans
    (Schoenflies.localDirs_mono (star.add (i := i) rfl)))
  let T := {j | firstEnd a b j = firstEnd a b i}
  have poly (j) (_ : j ∈ T) := (g.side j).2.2.1
  rw [star,PolySet.unionDirs (PolySet.finite (finite_singleton _)) (PolySet.biUnion
    (toFinite T) poly),PolySet.pointDirs _ (finite_singleton _),empty_union,
    PolySet.biUnionDirs (toFinite T) poly]
  intro z h
  obtain ⟨j,k,v⟩ := mem_iUnion₂.mp h
  have w : m i.1 ∈ piece A B j := Schoenflies.mem_of_mem_localDirs v
  have eq := g.graph.unique (g.off i.1) ((g.side j).1 w)
  have same : i = j := by
    rcases i with ⟨s,_|_⟩ <;> rcases j with ⟨t,_|_⟩ <;> change s = t at eq <;> subst t
    · rfl
    · exact (g.ne s (show b s = a s from k).symm).elim
    · exact (g.ne s (show a s = b s from k)).elim
    rfl
  subst j
  exact (g.side i).2.2.2.le v

end Pins

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
