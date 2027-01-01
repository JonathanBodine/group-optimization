import GeneralDeltaIP.AstraDisk.Attach

/-! # Every connected dual incidence certificate has a full contour -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {P : Set V} {x : F} {s t : Record E F} {i j : Port E}
    {L M N : List (Record E F)} {A B C : List (Port E)}

variable [Fintype E]

def active (a b : E → V) := range a ∪ range b

omit [Fintype E] in
lemma owner_mem (a b : E → V) (i : Port E) : owner a b i ∈ active a b :=
  (owner_pair i).elim (fun h ↦ .inl ⟨_,h.1.symm⟩) (fun h ↦ .inr ⟨_,h.1.symm⟩)

lemma Plan.expand (g : Plan a b c d) (h : Cluster a b c d P L x)
    (l : owner a b i ∈ P) (r : owner a b (twin i) ∉ P) :
    ∃ W, Cluster a b c d (insert (owner a b (twin i)) P) W x := by
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp ((h.keys _).mpr l)
  have k : s.dst ∈ ({c (twin s.key).1,d (twin s.key).1} : Set F) :=
    (h.trail.step s m).le (.inr rfl)
  obtain ⟨t,N,q,eq,v⟩ := (g.rotations (owner a b (twin s.key))).first (mem_ports.mpr rfl) k
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp m
  refine ⟨_,h.splice r q eq ?_⟩
  intro j
  rw [← mem_ports,← v]
  exact used_map

lemma Plan.full (g : Plan a b c d) (p : Port E) : ∃ L x, Cluster a b c d (active a b) L x := by
  let U := active a b
  let D := {P | P ⊆ U ∧ owner a b p ∈ P ∧ ∃ L x, Cluster a b c d P L x}
  have fin : D.Finite :=
    ((finite_range a).union (finite_range b)).powerset.subset (fun _ m ↦ m.1)
  have ne : D.Nonempty := ⟨_,singleton_subset_iff.mpr (owner_mem a b p),rfl,g.start p⟩
  obtain ⟨P,⟨sub,root,L,x,h⟩,max⟩ := D.exists_max_image Set.ncard fin ne
  have closed (i) (m : owner a b i ∈ P) : owner a b (twin i) ∈ P := by
    by_contra bad
    obtain ⟨W,k⟩ := g.expand h m bad
    have le := max (insert (owner a b (twin i)) P)
      ⟨insert_subset (owner_mem ..) sub,.inr root,W,x,k⟩
    rw [Set.ncard_insert_of_notMem bad (((finite_range a).union (finite_range b)).subset sub)] at le
    omega
  let w : Bits V := fun u ↦ if u ∈ P then 1 else 0
  have eq (e) : w (a e) = w (b e) := by
    have r : a e ∈ P ↔ b e ∈ P := ⟨closed (e,false),closed (e,true)⟩
    simp [w,r]
  have const := g.connected w (by
    rintro _ _ _ _ ⟨e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact eq _
    exact (eq _).symm)
  have all : U ⊆ P := by
    intro u m
    by_contra bad
    have k := const _ (sub root) _ m
    simp [w,root,bad] at k
  exact ⟨L,x,show Cluster a b c d U L x from (Subset.antisymm sub all) ▸ h⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
