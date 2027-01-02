import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.AlternatingEulerToursHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

open Cutwidth

variable [Fintype V] [Fintype E]

open Finset

variable [DecidableEq V]

variable {H' : SignedGraph V E} {a q b : ℕ}

open Shared.Flow GainGraphs
open private Shared.Flow.Equality.telescope from GroupOptimization.DeltaModularIP.Shared.Flow.Equality

variable {C : (underlying H').ConnectedComponent}

variable {C : (underlying H').ConnectedComponent}

section

omit [Fintype V] [Fintype E]

theorem disjointWitnesses_aux_order {n} {S T : Set (Fin n)} (s : S.OrdConnected)
    (t : T.OrdConnected) (d : Disjoint S T) {x y} (hx : x ∈ S) (hy : y ∈ T)
    (lt : x ≤ y) : ∀ a ∈ S, ∀ b ∈ T, a < b := by
  intro a ha b hb
  have h : a < y := lt_of_not_ge fun le ↦ Set.disjoint_left.mp d (s.out hx ha ⟨lt,le⟩) hy
  exact lt_of_not_ge fun le ↦ Set.disjoint_left.mp d ha (t.out hb hy ⟨le,h.le⟩)

theorem disjointWitnesses_aux_sort {n m} (S : Fin m → Set (Fin n))
    (hs : ∀ i, (S i).Nonempty) (hc : ∀ i, (S i).OrdConnected)
    (hd : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    ∃ p : Equiv.Perm (Fin m), ∀ i j, i < j →
      ∀ a ∈ S (p i), ∀ b ∈ S (p j), a < b := by
  choose x hx using hs
  refine ⟨Tuple.sort x, fun i j h ↦ disjointWitnesses_aux_order (hc _) (hc _)
    (hd ((Tuple.sort x).injective.ne h.ne)) (hx _) (hx _) (Tuple.monotone_sort x h.le)⟩

theorem disjointWitnesses_aux_opposite (x y : ℤˣ) (h : x ≠ y) : y = -x := by
  rcases Int.units_eq_one_or x with h'|h' <;> rcases Int.units_eq_one_or y with g|g <;>
    simp_all

open scoped Classical

theorem disjointWitnesses_aux_word (τ : EulerTour H' C)
    {x x' y y' : Fin τ.n} (h : x < x') (k : y < y')
    (dis : Disjoint (Set.Icc x x') (Set.Icc y y'))
    (link : (τ.v x = τ.v y' ∧ τ.v x' = τ.v y ∧ τ.d x = τ.d y' ∧ τ.d x' = τ.d y) ∨
      (τ.v x = τ.v y ∧ τ.v x' = τ.v y' ∧ τ.d x ≠ τ.d y ∧ τ.d x' ≠ τ.d y')) :
    H'.Word ((Ioc x x').map τ.e ∪ (Ioc y y').map τ.e) := by
  have dj : Disjoint (Ioc x x') (Ioc y y') := disjoint_left.mpr fun i a b ↦
    Set.disjoint_left.mp dis ⟨(mem_Ioc.mp a).1.le,(mem_Ioc.mp a).2⟩
      ⟨(mem_Ioc.mp b).1.le,(mem_Ioc.mp b).2⟩
  refine ⟨⟨τ.e x',mem_union_left _ (mem_map.mpr ⟨_,mem_Ioc.mpr ⟨h,le_rfl⟩,rfl⟩)⟩,?_⟩
  intro v
  rw [sum_union ((disjoint_map _).mpr dj), alternatingEulerTours_aux_sum τ v x x' h.le,
    alternatingEulerTours_aux_sum τ v y y' k.le]
  rcases link with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · rw [a,b,c,d]; abel
  rw [a,b,disjointWitnesses_aux_opposite _ _ c,disjointWitnesses_aux_opposite _ _ d]
  simp only [Units.val_neg]
  split_ifs <;> abel

end
end GroupOptimization.DeltaModularIP
end
