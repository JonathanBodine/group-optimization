import GeneralDeltaIP.LooseLinkage.Results

/-! # Interpreting exposed ports as terminals and defects

An uncovered port contributes a terminal precisely when its mate
belongs to a requested pool. The other uncovered ports are charged
to the two original defect sets.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.BalancePorts

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {D : Digraph (State V)}
  {A B X Y Z : Finset (State V)} {n p : ℕ}

theorem no_loop (showD : Displays f D) (x) : ¬ Edge D x x := by
  rintro (eq | e)
  · exact mate_distinct x eq.symm
  obtain ⟨i, step⟩ := showD.1 e
  have same : x.1 = (mate x).1 := rfl
  rcases step with ⟨a, b⟩ | ⟨a, b⟩
  · rw [b, a] at same
    exact (f i).diff same
  rw [b, a] at same
  exact (f i).diff same.symm

theorem mate_inj : Function.Injective (mate (V := V)) :=
  Function.LeftInverse.injective (g := mate) mate_twice

theorem port_size (A : Finset (State V)) : (A.image mate).card = A.card :=
  card_image_of_injective _ mate_inj

theorem separate (dis : Disjoint A B) : Disjoint (A.image mate) (B.image mate) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, eq⟩ := mem_image.mp hy
  exact disjoint_left.mp dis ha (mate_inj eq ▸ hb)

theorem source_size {T : Finset (State V)} (sub : A ⊆ T)
    (h : n ≤ (A.image mate \ Z).card) :
    n ≤ (T.filter (fun x ↦ mate x ∉ Z) ∩ A).card := by
  refine h.trans (card_le_card_of_injOn mate ?_ mate_inj.injOn)
  intro x m
  obtain ⟨a, b⟩ := mem_sdiff.mp m
  obtain ⟨y, hy, rfl⟩ := mem_image.mp a
  rw [mate_twice]
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub hy, b⟩, hy⟩

variable [Fintype V]

theorem missing (A X : Finset (State V)) (x) :
    x ∉ available A \ X ↔ x ∈ A.image mate ∨ x ∈ X := by
  simp only [available, mem_sdiff, mem_univ, true_and]
  tauto

theorem trace (showD : Displays f D) (sheet : Sheet (A ∪ B))
    (pairs : Pairs (Edge D) Z) (hx : X.card ≤ p) (hy : Y.card ≤ p)
    (rest : ∀ x, x ∉ Z → x ∉ A.image mate → x ∉ B.image mate → x ∈ X ∨ x ∈ Y) :
    Routes D ((A ∪ B).filter fun x ↦ mate x ∉ Z) (2*p) := by
  let S := (A ∪ B).filter fun x ↦ mate x ∉ Z
  have allowed : Z ⊆ available S := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun h ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hy).2 hx
  have cost : available S \ Z ⊆ X ∪ Y := by
    intro x h
    obtain ⟨a, b⟩ := mem_sdiff.mp h
    have out : x ∉ (A ∪ B).image mate := by
      intro m
      obtain ⟨y, hy, rfl⟩ := mem_image.mp m
      exact (mem_sdiff.mp a).2 (mem_image_of_mem mate (mem_filter.mpr ⟨hy, b⟩))
    rw [image_union, mem_union, not_or] at out
    exact mem_union.mpr (rest _ b out.1 out.2)
  have small := (card_le_card cost).trans (card_union_le ..)
  have matched : Pairs (Edge D) (available S \ (available S \ Z)) := by
    rwa [Finset.sdiff_sdiff_eq_self allowed]
  have sh : Sheet S := fun x m h ↦ sheet _ (mem_filter.mp m).1 (mem_filter.mp h).1
  obtain ⟨k, P, bound, reg, dis⟩ := tracePairs f D showD S _ sh sdiff_subset matched
  change Routes D S _
  exact ⟨k, P, by omega, reg, dis⟩

end GroupOptimization.GeneralDeltaIP.Flow.BalancePorts
