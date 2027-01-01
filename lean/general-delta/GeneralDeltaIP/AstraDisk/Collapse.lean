import GeneralDeltaIP.AstraDisk.Branches

/-! # Contracting the disjoint inside branches onto representatives -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Scenery WallGraph
open scoped Classical

namespace Levels

variable {E V K : Type} {m n k : ℕ} {G : Scene E V} {S : Set E} {O : Set V}
    {f : V → ℕ} {o : V} {π : V → K} {g : Option (Grid.Vertex n) → K}
    {P : Fin (n+1) → Set K} {x : V} {i : Fin (n+1)}


variable {R : Option (Grid.Vertex n) → Set V} {H : Set E}
    {p : Fin (m+1) → V} {t : Fin (n+1) → V} {B : Set V}

structure Collapse (R : Option (Grid.Vertex n) → Set V)
    (j : Option (Grid.Vertex n) → V) (u : V → V) : Prop where
  pick : ∀ k, j k ∈ R k
  keep : ∀ v ∈ plain R, u v = v
  shrink : ∀ k, ∀ v ∈ R k, u v = j k

lemma collapse (model : Model G.a G.b S Cylinder.src Cylinder.dst R) :
    ∃ j u, Collapse R j u := by
  choose j m using model.live
  let u (v) := if h : ∃ k, v ∈ R k then j h.choose else v
  refine ⟨j,u,m,?_,?_⟩
  · intro v h
    exact dite_eq_right (fun e ↦ h (mem_iUnion.mpr e))
  intro k v h
  have l : ∃ i, v ∈ R i := ⟨_,h⟩
  rw [show u v = j l.choose from dite_eq_left l]
  exact congrArg j (model.apart _ _ _ l.choose_spec h)

variable {j : Option (Grid.Vertex n) → V} {u : V → V}

lemma Collapse.injective (c : Collapse R j u) (model : Model G.a G.b S Cylinder.src Cylinder.dst R) :
    Injective j := fun i l e ↦ model.apart _ _ _ (c.pick i) (e.symm ▸ c.pick l)

lemma Collapse.only (c : Collapse R j u) (h : x ∈ plain R) : x ∉ range j := by
  rintro ⟨k,rfl⟩
  exact h (mem_iUnion.mpr ⟨_,c.pick k⟩)

lemma Collapse.pre (c : Collapse R j u) (v : V) (m : v ∈ plain R) :
    u x = v → x = v := by
  intro eq
  by_cases p : x ∈ plain R
  · exact (c.keep _ p).symm.trans eq
  obtain ⟨k,l⟩ := mem_iUnion.mp (not_not.mp p)
  exact (c.only m ⟨k,(c.shrink _ _ l).symm.trans eq⟩).elim

lemma Collapse.fibers (c : Collapse R j u) (model : Model G.a G.b S Cylinder.src Cylinder.dst R)
    (z : V) : Tied G.a G.b S (u ⁻¹' {z}) := by
  by_cases b : z ∈ range j
  · obtain ⟨i,rfl⟩ := b
    have e : u ⁻¹' {j i} = R i := by
      refine Subset.antisymm ?_ (fun x m ↦ c.shrink _ _ m)
      intro x l
      have eq : u x = j i := l
      by_cases p : x ∈ plain R
      · exact (c.only p ⟨i,eq.symm.trans (c.keep x p)⟩).elim
      obtain ⟨k,m⟩ := mem_iUnion.mp (not_not.mp p)
      exact c.injective model ((c.shrink _ _ m).symm.trans eq) ▸ m
    rw [e]
    exact model.tied _
  have one (v : V) (m : v ∈ u ⁻¹' {z}) : v = z := by
    by_cases p : v ∈ plain R
    · exact (c.keep v p).symm.trans m
    obtain ⟨i,h⟩ := mem_iUnion.mp (not_not.mp p)
    exact (b ⟨_,(c.shrink _ _ h).symm.trans m⟩).elim
  exact fun w _ _ m _ n ↦ congrArg w ((one _ m).trans (one _ n).symm)

end Levels

end GroupOptimization.GeneralDeltaIP.Astra.Disk
