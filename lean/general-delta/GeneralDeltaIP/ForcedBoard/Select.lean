import GeneralDeltaChallenges.Segments
import GeneralDeltaIP.Tracks.Select
import GeneralDeltaIP.IndependentSet.Results

/-! # Avoiding the other selected segments

The outdegree bound on heavy contacts is independent of the original
number of segments. Select an independent set and lose fewer than
the contact threshold for each other selected segment.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Homes

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

open Tracks

theorem spare (P : Linkage D n) (L : Fin r → List (State V)) (i : Fin r)
    (light : ∀ j, i ≠ j → j ∉ crowded P L z) (size : k + r*z ≤ n) :
    ∃ e : Fin k ↪ Fin n, ∀ j, i ≠ j → ∀ a, Disjoint (used (P.paths (e a)).verts) (used (L j)) := by
  let hit (j : Fin r) := univ.filter fun a ↦ ¬ Disjoint (used (P.paths a).verts) (used (L j))
  let J := univ.erase i
  let bad := J.biUnion hit
  have bound (j) (hj : j ∈ J) : (hit j).card ≤ z := by
    apply le_of_lt
    exact lt_of_not_ge fun h ↦ light j (mem_erase.mp hj).1.symm (mem_filter.mpr ⟨mem_univ _,h⟩)
  have cost : bad.card ≤ r*z := calc
    _ ≤ ∑ j ∈ J, (hit j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ J, z := sum_le_sum bound
    _ = J.card * z := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_univ J)
  have count : k ≤ (univ \ bad).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨Y,sub,eq⟩ := exists_subset_card_eq count
  refine ⟨(Y.orderEmbOfFin eq).toEmbedding,?_⟩
  intro j ne a
  exact by_contra fun h ↦ (mem_sdiff.mp (sub (Y.orderEmbOfFin_mem eq a))).2
    (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end GroupOptimization.GeneralDeltaIP.Flow.Homes
