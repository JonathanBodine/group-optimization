import GeneralDeltaChallenges.GridPairColumns
import GeneralDeltaIP.GridPass.Basic
import GeneralDeltaIP.GridCapacity.Results
import GeneralDeltaIP.GridLoop.Results

/-! # Assigning columns to a new ordered pair

We keep the reserved labels in the space. New links skip the reserved
labels before the tests for other pairs. Contractions independent of the
circuit span then preserve all previous component ranks.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {Y D S B J L : Set E}
    {P : Set (Set E)} {K : Set (Set E × Set E)} {p : Set E × Set E}
    {M : Set E × Set E → Set E} {n b c h t s : ℕ}

theorem avoid_nullity (U : Space E) (J D : Set E) :
    nullity U J ≤ nullity U (J \ D) + D.ncard := by
  have rank := Linking.mono U (show J \ D ⊆ J from Set.sdiff_subset)
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard J D
  have small := Set.ncard_le_ncard (Set.inter_subset_right (s := J) (t := D))
  unfold nullity
  omega

omit [Fintype E] in
theorem Assigned.insert (rest : Assigned U Y (K \ {p}) M c)
    (new : PairColumns U Y p.1 p.2 L) (num : L.ncard = c) (sep : Disjoint L D)
    (avoid : ∀ q ∈ K \ {p}, Disjoint (M q) (D ∪ L)) :
    ∃ N, Assigned U Y K N c ∧ ∀ q ∈ K, Disjoint (N q) D := by
  let N := fun q ↦ if q = p then L else M q
  have value : N p = L := by simp [N]
  have other (q) (ne : q ≠ p) : N q = M q := by simp [N,ne]
  refine ⟨N,⟨?_,?_,?_⟩,?_⟩
  · intro q mem
    by_cases eq : q = p
    · rwa [eq,value]
    rw [other _ eq]
    exact rest.cols _ ⟨mem,eq⟩
  · intro q mem
    by_cases eq : q = p
    · rwa [eq,value]
    rw [other _ eq]
    exact rest.size _ ⟨mem,eq⟩
  · intro q mem r inside ne
    by_cases e : q = p
    · have diff := ne.symm.trans_eq e
      rw [e,value,other _ diff]
      exact ((avoid r ⟨inside,diff⟩).mono_right Set.subset_union_right).symm
    rw [other _ e]
    by_cases f : r = p
    · rw [f,value]
      exact (avoid q ⟨mem,e⟩).mono_right Set.subset_union_right
    rw [other _ f]
    exact rest.apart q ⟨mem,e⟩ r ⟨inside,f⟩ ne
  intro q mem
  by_cases eq : q = p
  · rwa [eq,value]
  rw [other _ eq]
  exact (avoid q ⟨mem,eq⟩).mono_right Set.subset_union_left

omit [Fintype E] in
theorem PairTest.lower {C F : Set E} (h : PairTest U Y C F t) (le : b ≤ t) :
    PairTest U Y C F b := fun _ x y ↦ le.trans (h _ x y)

end GroupOptimization.GeneralDeltaIP.Grid
