module

public import GroupOptimization.WallLines.Sparse
import all GroupOptimization.WallContacts.Sample
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Grouping by exact contact neighborhoods

One large group of the clipped forward paths either has enough common
neighbors to apply Lemma C.2, or has enough common nonneighbors for
the path construction inside the blocks.
-/

namespace GroupOptimization.WallBridge.Lines

open DirectedPaths OrderedReturns FenceTraversals Blocks Contacts Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {D H : Digraph V} {Z : Set V}
    {W p f g u v s k n r : ℕ} {A : Linkage D f} {B : Linkage D g}
    {P : Chain D W p} {R : Linkage D r} {F : Linkage D W}

omit [DecidableEq V] in
public theorem swap (h : Choice H Z B A u v s) : Choice H Z A B u v s := by
  obtain ⟨L,T,M,ho,hs,he,hz⟩ := h
  exact ⟨L,T,M,ho,hs.symm,he,hz⟩

private theorem dense (a : Fin k ↪ Fin f) (b : Fin n ↪ Fin g)
    (hb : B.arcGraph ≤ H) (bz : ∀ x, B.UsesVertex x → x ∈ Z)
    (h : Supply (restrictL A a) (restrictL B b) u v s) : Choice H Z A B u v s := by
  obtain ⟨L,T,M,⟨e,he⟩,ht,⟨t,m,_,h₁,h₂⟩,hm,hh⟩ := h
  refine ⟨L,T,M,⟨ht.1,ht.2,fun x hx ↦ ⟨hm x hx,fun j ↦ hh j x hx⟩⟩,
    .inl ⟨⟨e.trans a,he⟩,⟨m.trans b,h₂⟩⟩,?_,?_⟩
  · rintro _ _ ⟨i,hi⟩
    exact hb ⟨b (t i),belongs (h₁ i) hi⟩
  rintro x ⟨i,hi⟩
  exact bz x ⟨b (t i),(h₁ i).sublist.subset hi⟩

/-- Select inside any band satisfying the middle-block conditions.
The group size counts clipped forward paths. The return bound refers
to the full, minimally rerouted linkage. -/
public theorem choose [Fintype V] (hu : 0 < u) (hv : 0 < v)
    (N : Normal P) (C : Frame P Z A B (middleCount u v s) u)
    (hf : 2^g * max (u+s) (Sweep.K (u,v,s)*r) ≤ f) (hg : Sweep.z (u,v,s)+(u+s) ≤ g)
    (ha : Pieces A F) (hb : Pieces B R) (hm : RelMinimal R F.arcGraph)
    (inc : P.graph ≤ H) (ac : A.arcGraph ≤ H) (bc : B.arcGraph ≤ H)
    (az : ∀ x, A.UsesVertex x → x ∈ Z) (bz : ∀ x, B.UsesVertex x → x ∈ Z) :
    Choice H Z A B u v s := by
  classical
  let label (j : Fin f) := univ.filter fun i ↦ Meets (A.paths j) (B.paths i)
  obtain ⟨nb,big⟩ := Fintype.exists_le_card_fiber_of_mul_le_card label
    (n := max (u+s) (Sweep.K (u,v,s)*r)) (by simpa [Fintype.card_finset] using hf)
  let group := univ.filter fun j ↦ label j = nb
  have neighbors (j) (hj : j ∈ group) (i) : i ∈ nb ↔ Meets (A.paths j) (B.paths i) := by
    rw [←(mem_filter.mp hj).2]
    simp [label]
  by_cases deg : Sweep.z (u,v,s) ≤ nb.card
  · let a := group.orderEmbOfCardLe (le_of_max_le_right big)
    let b := nb.orderEmbOfCardLe deg
    have cross : Crosses (restrictL B b.toEmbedding) (restrictL A a.toEmbedding) := by
      intro i j
      obtain ⟨x,hx,hy⟩ := (neighbors (a j) (group.orderEmbOfCardLe_mem _ _) _).mp
        (nb.orderEmbOfCardLe_mem _ i)
      exact ⟨x,hy,hx⟩
    obtain ⟨e,he⟩ := ha
    obtain ⟨d,hd⟩ := hb
    rcases Sweep.ordered_intersections hu hv R F hm _ _
      ⟨b.toEmbedding.trans d,fun i ↦ hd (b i)⟩ ⟨a.toEmbedding.trans e,fun i ↦ he (a i)⟩ cross
      with h|h
    · exact swap (dense _ _ ac az h)
    · exact dense _ _ bc bz h
  have many : u+s ≤ (nbᶜ).card := by rw [card_compl,Fintype.card_fin]; omega
  let a := group.orderEmbOfCardLe (le_of_max_le_left big)
  let b := nbᶜ.orderEmbOfCardLe many
  apply sparse hu hv C N H inc a.toEmbedding b.toEmbedding
  exact fun i j h ↦ mem_compl.mp (nbᶜ.orderEmbOfCardLe_mem many j)
    ((neighbors (a i) (group.orderEmbOfCardLe_mem _ i) _).mpr h)

end GroupOptimization.WallBridge.Lines
