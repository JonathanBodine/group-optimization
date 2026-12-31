import GeneralDeltaChallenges.RuralRails
import GeneralDeltaIP.WallGraphSector.Results

/-! # Two connected sets with three disjoint exits meeting both -/

namespace GroupOptimization.GeneralDeltaIP.Rural.Bridging

open WallGraph

variable {E V : Type} {a b : E → V} {H : Set E} {A Z U W : Set V}

theorem assemble (q : Fin 3 → V) (F : Fin 3 → Set V)
    (pair : Pairwise (fun i j ↦ Disjoint (F i) (F j)))
    (arms : ∀ i, q i ∈ F i ∧ F i ⊆ A ∧ (F i ∩ Z).Nonempty ∧
      Tied a b H (F i) ∧ Disjoint (F i) U ∧ Disjoint (F i) W)
    (dis : Disjoint U W)
    (start : U ⊆ A) (finish : W ⊆ A) (live : U.Nonempty) (last : W.Nonempty)
    (first : Tied a b H U) (second : Tied a b H W)
    (left : ∀ i, Tied a b H (insert (q i) U))
    (right : ∀ i, Tied a b H (insert (q i) W)) :
    ∃ (q : Fin 3 → V) (R : Fin 3 → Bool → Set V), Theta a b H q R ∧
      body q R ⊆ A ∧ Exits a b H A Z (body q R) q := by
  let R (_ : Fin 3) : Bool → Set V := fun j ↦ if j then W else U
  have unique (i j) (h : q j ∈ F i) : i = j :=
    by_contra fun ne ↦ Set.disjoint_left.mp (pair ne) h (arms j).1
  have away (i j : Fin 3) (u : Bool) : Disjoint (F i) (R j u) := by
    cases u
    · exact (arms i).2.2.2.2.1
    exact (arms i).2.2.2.2.2
  refine ⟨q,R,⟨?_,?_,fun _ _ ↦ dis,?_,?_⟩,?_,F,pair,?_⟩
  · intro i j eq
    exact unique i j (eq ▸ (arms i).1)
  · exact fun i j k ↦ Set.disjoint_left.mp (away k i j) (arms k).1
  · intro i k j
    cases j
    · exact live.mono (Set.subset_inter Set.Subset.rfl Set.Subset.rfl)
    exact last.mono (Set.subset_inter Set.Subset.rfl Set.Subset.rfl)
  · intro i j
    cases j
    · exact ⟨first,left i⟩
    exact ⟨second,right i⟩
  · rintro _ (⟨i,rfl⟩|⟨i,j,h⟩)
    · exact (arms i).2.1 (arms i).1
    cases j
    · exact start h
    exact finish h
  intro i
  refine ⟨(arms i).2.1,(arms i).2.2.2.1,?_,(arms i).2.2.1⟩
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨(arms i).1,.inl (Set.mem_range_self _)⟩)
  rintro _ ⟨h,(⟨j,rfl⟩|⟨k,u,h'⟩)⟩
  · exact congrArg q (unique i j h).symm
  exact (Set.disjoint_left.mp (away i k u) h h').elim

end GroupOptimization.GeneralDeltaIP.Rural.Bridging
