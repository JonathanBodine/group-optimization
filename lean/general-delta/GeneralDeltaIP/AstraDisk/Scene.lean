import GeneralDeltaIP.AstraDisk.Arrange

/-! # The compact connected sets before pixelation -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

variable {c v e : ℕ} {M : Marking c v e}
    {a b : Fin e → Fin v} {p : Fin v → Plane} {J A B : Fin e → Set Plane}
    {m d : Fin e → Plane} {o : Directions e}

def mark (M : Marking c v e) (j : Fin e) := lattice (loc M (.inr j))

def node (M : Marking c v e) (u : Fin v) := lattice (loc M (.inl u))

def corner (i : GroupPair c) := lattice (unfin i)

lemma mark.inj (h : Unique M) : Injective (mark M) :=
  fun _ _ eq ↦ Sum.inr.inj (loc_inj h (lattice_inj eq))

lemma node.off (h : Unique M) (u) : node M u ∉ range (mark M) := by
  rintro ⟨j,k⟩
  exact nomatch loc_inj h (lattice_inj k)

lemma corner.mark (i : GroupPair c) (j : Fin e) :
    corner i = mark M j ↔ M (.inr j) = some i := by
  rw [eq_comm,corner,Clusters.mark,lattice_inj.eq_iff,loc_eq]

structure Scene (a b : Fin e → Fin v) (M : Marking c v e) (o : Directions e)
    (S : Fin v → Set XY) : Prop where
  unique : Unique M
  ne : ∀ j, a j ≠ b j
  compact : ∀ u, IsCompact (S u)
  con : ∀ u, IsConnected (S u)
  hit : ∀ u, node M u ∈ S u
  meet : ∀ u w, u ≠ w → S u ∩ S w ⊆ range (mark M)
  inc : ∀ j u, mark M j ∈ S u → u = a j ∨ u = b j
  left : ∀ j, LocalRay (S (a j)) (mark M j) (delta (o j))
  right : ∀ j, LocalRay (S (b j)) (mark M j) (delta (turn (o j)))
  marked : ∀ i u, corner i ∈ S u \ range (mark M) ↔ M (.inl u) = some i

lemma scene (h : PlaneGraph a b) (k : Unique M) (o : Directions e) :
    ∃ S, Scene a b M o S := by
  obtain ⟨p,J,inj,t⟩ := h
  choose m d A B q using fun j ↦ splitAt (t.edge j).1 (t.edge j).2
  have g : Pins a b p J m d A B := ⟨inj,t,q⟩
  obtain ⟨H,z⟩ := g.arrange k o
  let S := fun u ↦ H '' star p a b A B u
  have vertex (u) : H (p u) = node M u := z.vertex u
  have edge (j) : H (m j) = mark M j := z.edge j
  have hit (u) : node M u ∈ S u := ⟨_,star.vertex u,vertex u⟩
  refine ⟨S,k,g.ne,fun u ↦ (g.poly u).compact.image z.continuous,
    fun u ↦ (g.con u).image H z.continuous.continuousOn,hit,?_,?_,?_,?_,?_⟩
  · rintro u w ne _ ⟨⟨x,h,rfl⟩,l⟩
    obtain ⟨j,rfl⟩ := g.different h (z.inject.mem_set_image.mp l) ne
    exact ⟨j,(edge j).symm⟩
  · intro j u h
    rw [← edge] at h
    exact g.mark j (z.inject.mem_set_image.mp h)
  · intro j
    rw [← edge]
    exact localRay (g.poly _) (g.direction (j,false)) z.continuous z.inject (z.germ j)
  · intro j
    rw [← edge,delta_turn]
    exact localRay (g.poly _) (g.direction (j,true)) z.continuous z.inject (reverseGerm (z.germ j))
  intro i u
  constructor
  · rintro ⟨l,n⟩
    by_cases r : ∃ x, M x = some i
    · obtain ⟨w|j,eq⟩ := r
      · have e : H (p w) = corner i := (z.vertex w).trans (congrArg lattice ((loc_eq _ _).mpr eq))
        rw [← e] at l
        obtain rfl := g.vertex (u := w) (w := u) (z.inject.mem_set_image.mp l)
        exact eq
      exact (n ⟨j,((corner.mark i j).mpr eq).symm⟩).elim
    exact (z.avoids i (not_exists.mp r) u l).elim
  intro eq
  rw [show corner i = node M u from congrArg lattice ((loc_eq _ _).mpr eq).symm]
  exact ⟨hit u,node.off k u⟩

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
