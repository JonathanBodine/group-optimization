import GeneralDeltaIP.CompletePorts.Arcs
import GeneralDeltaIP.CriticalLift.Sites

/-! # Completing a given linkage to a permutation

Follow the path successor and then take its mate. This gives an
injection of the available ports into themselves, hence a bijection.
Every prescribed step occurs, since its target has a preimage and
the successor relation determines that preimage uniquely.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset LinkCover
open scoped Classical

theorem completePorts {V : Type} [Fintype V] {D : Digraph (State V)} {S : Finset (State V)}
    {n : ℕ} (L : Linkage D n) (left : L.starts = S) (right : L.ends = S.image mate) :
    ∃ τ : State V → State V, Set.BijOn τ (available S) (available S) ∧
      (∀ x ∈ available S, Edge D x (τ x)) ∧
      (∀ x ∈ available S, τ x = mate x ∨ L.arcGraph.Adj x (mate (τ x))) ∧
      (∀ ⦃x y⦄, L.arcGraph.Adj x y → x ∈ available S ∧ τ x = mate y ∧ x ≠ y) ∧
      (∀ x, ¬ L.UsesVertex x → x ∈ available S ∧ τ x = mate x) := by
  have pick (x) : ∃ y, x ∈ available S → Next L x y := by
    by_cases hx : x ∈ available S
    · obtain ⟨y, hy⟩ := successor L x (by rw [right]; exact (mem_sdiff.mp hx).2)
      exact ⟨y, fun _ ↦ hy⟩
    exact ⟨x, fun h ↦ (hx h).elim⟩
  choose next step using pick
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  have target {x y} (h : Next L x y) : mate y ∈ available S := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro mem
    obtain ⟨z, hz, eq⟩ := mem_image.mp mem
    have miss := h.not_start
    rw [left] at miss
    exact miss (inj eq ▸ hz)
  let τ := mate ∘ next
  have maps : Set.MapsTo τ (available S) (available S) := fun x hx ↦ target (step x hx)
  have bij : Set.BijOn τ (available S) (available S) := by
    apply ((available S).finite_toSet.injOn_iff_bijOn_of_mapsTo maps).mp
    exact fun x hx y hy eq ↦ (step x hx).injective ((inj eq).symm ▸ step y hy)
  have follows {x y} (h : Next L x y) : x ∈ available S ∧ τ x = mate y := by
    obtain ⟨z, hz, eq⟩ := bij.2.2 (target h)
    have same : z = x := (step z hz).injective ((inj eq).symm ▸ h)
    exact same ▸ (show z ∈ available S ∧ τ z = mate y from ⟨hz, eq⟩)
  refine ⟨τ, bij, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (step x hx).adj with same | edge
    · exact Or.inl (congrArg mate same.symm)
    exact Or.inr (by simpa only [τ, Function.comp_apply, mate_twice] using edge)
  · intro x hx
    rcases (step x hx).arc with same | arc
    · exact Or.inl (congrArg mate same.symm)
    exact Or.inr (by simpa only [τ, Function.comp_apply, mate_twice] using arc)
  · intro x y arc
    obtain ⟨h, ne⟩ := next_of_arc arc
    exact ⟨(follows h).1, (follows h).2, ne⟩
  · exact fun x miss ↦ follows (Or.inl ⟨rfl, fun i hi ↦ miss ⟨i, hi⟩⟩)

end GroupOptimization.GeneralDeltaIP.Flow
