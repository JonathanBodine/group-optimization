import GeneralDeltaIP.GridProtect.Results
import GeneralDeltaIP.GridTestShrink.Results

/-! # Keeping a family of terminal pairs connected while thinning a set -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

theorem preserveOne : PreserveOne := preserveOne_of_shrink testShrink

variable {E : Type} [Fintype E] {U : Space E} {S Z Y C D : Set E} {b : ℕ}

theorem PairTest.fewer (link : PairTest (center U Z) Y C D b) (sub : S ⊆ Z) :
    PairTest (center U S) Y C D b := by
  unfold PairTest at *
  rw [← center_union] at link ⊢
  exact link.fewer (Set.union_subset_union_left _ sub)

theorem preserveMany_of_test (test : TestPair) : PreserveMany := by
  intro n b hn hb
  obtain ⟨t,high,step⟩ := preserveOne n b hn hb
  refine ⟨t,high,?_⟩
  intro p u hu
  induction p with
  | zero =>
    refine ⟨u,le_rfl,?_⟩
    intro E _ U P K Z _ _ _ size _ _ many
    have empty : ¬ K.Nonempty := fun ne ↦ ((Set.ncard_pos K.toFinite).mpr ne).ne' size
    exact ⟨Z,Set.Subset.rfl,many,fun q mem ↦ (empty ⟨q,mem⟩).elim⟩
  | succ p ih =>
    obtain ⟨v,uv,rest⟩ := ih
    obtain ⟨h,vh,one⟩ := step v (hu.trans uv)
    refine ⟨h,uv.trans vh,?_⟩
    intro E _ U P K Z excluded direct sub size off linked many
    obtain ⟨q,mem⟩ := (Set.ncard_pos K.toFinite).mp (show 0 < K.ncard by omega)
    have pair := sub mem
    let A := (⋃₀ P) \ (q.1 ∪ q.2)
    have inside : q.1 ∪ q.2 ⊆ ⋃₀ P :=
      Set.union_subset (Set.subset_sUnion_of_mem pair.1) (Set.subset_sUnion_of_mem pair.2.1)
    have all : center (center U A) (q.1 ∪ q.2) = center U (⋃₀ P) := by
      rw [← center_union,Set.sdiff_union_of_subset inside]
    have low : nullity (center U A) (q.1 ∪ q.2) = 2 :=
      (test U P q.1 q.2 direct pair).2.1
    obtain ⟨R,rz,big,first⟩ := one (center U A) q.1 q.2 Z
      (paddedExclusion n U A excluded).1 (direct.apart _ pair.1 _ pair.2.1 pair.2.2)
      (off.mono_left inside) low.le (linked q mem) (by rwa [all])
    rw [all] at big
    have firstTest : PairTest (center U R) (⋃₀ P) q.1 q.2 b := by
      change Connects (center (center U R) A) q.1 q.2 b
      rwa [← center_union,Set.union_comm,center_union]
    have count : (K \ {q}).ncard = p := by
      rw [Set.ncard_sdiff_singleton_of_mem mem,size]
      omega
    obtain ⟨S,sr,large,keep⟩ := rest U P (K \ {q}) R excluded direct
      (Set.sdiff_subset.trans sub) count (off.mono_right rz) (fun i hi ↦ linked i hi.1) big
    refine ⟨S,sr.trans rz,large,?_⟩
    intro i hi
    by_cases eq : i = q
    · subst i
      exact firstTest.fewer sr
    exact keep i ⟨hi,eq⟩

end GroupOptimization.GeneralDeltaIP.Grid
