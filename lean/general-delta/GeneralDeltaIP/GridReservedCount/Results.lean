import GeneralDeltaChallenges.GridReserved
import GeneralDeltaIP.GridTrim.Results
import GeneralDeltaIP.GridLong.Component
import GeneralDeltaIP.GridShorten.Results

/-! # Counting reserved circuits by the rank of long series classes -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P : Set (Set E)} {C D : Set E} {d h : ℕ}

/-- Each disjoint support supplies a coordinate outside the hull of the
coordinates already counted, as witnessed by the word on that support. -/
theorem Pieces.rank_bound (p : Pieces P) (W : Space E) (T : Set E)
    (hit : ∀ C ∈ P, ∃ e ∈ T ∩ C, ∃ x ∈ W, ∀ i, x i ≠ 0 ↔ i ∈ C) :
    P.ncard ≤ rk W (T ∩ ⋃₀ P) := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert C P fresh _ ih =>
    have old := ih (p.subset (Set.subset_insert _ _))
      (fun B b ↦ hit B (Set.mem_insert_of_mem _ b))
    have c : C ∈ insert C P := Set.mem_insert _ _
    obtain ⟨e,⟨et,ec⟩,x,hx,word⟩ := hit C c
    have live : e ∉ hull W (T ∩ ⋃₀ P) := by
      intro mem
      apply (word e).mpr ec
      refine (mem_hull W _ _).mp mem x ⟨hx,LinearMap.mem_ker.mpr ?_⟩
      funext i
      change x i = 0
      by_contra nz
      obtain ⟨B,b,ib⟩ := i.property.2
      exact Set.disjoint_left.mp (p.apart C c B (Set.mem_insert_of_mem _ b)
        (fun eq ↦ fresh (eq ▸ b))) ((word i).mp nz) ib
    have inc : insert e (T ∩ ⋃₀ P) ⊆ T ∩ ⋃₀ (insert C P) :=
      Set.insert_subset ⟨et,C,c,ec⟩ (Set.inter_subset_inter Set.Subset.rfl
        (Set.sUnion_mono (Set.subset_insert _ _)))
    have up : rk W (T ∩ ⋃₀ P) < rk W (insert e (T ∩ ⋃₀ P)) :=
      lt_of_le_of_ne (Linking.mono W (Set.subset_insert _ _)) (fun eq ↦ live eq.symm)
    rw [Set.ncard_insert_of_notMem fresh]
    exact old.trans_lt (up.trans_le (Linking.mono W inc))

theorem Reserved.meets (r : Reserved U P D (h * 2^(2*d+1)) d) (c : C ∈ P) :
    (thick (center (dual U) D) h ∩ C).Nonempty := by
  have off : Disjoint C D := r.off.symm.mono_left (Set.subset_sUnion_of_mem c)
  have diff : C \ D = C := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp off hi⟩
  have same : rk (free U D) C = rk U C := by
    rw [freeRank,diff,Set.disjoint_iff_inter_eq_empty.mp off,Set.ncard_empty,add_zero]
  have rank : rk (center (dual U) D) C ≤ 2*d + 1 := by
    have eq := cut_add_nullity (free U D) C
    have n : nullity (free U D) C = 1 := by
      rw [nullity,same]
      exact (r.circuit C c).nullity_eq
    rw [n,free,dual_dual] at eq
    rw [← eq]
    exact Nat.add_le_add_right (r.localCut C c) _
  by_contra miss
  have sub : C ⊆ C \ thick (center (dual U) D) h :=
    fun i hi ↦ ⟨hi,fun live ↦ miss ⟨i,live,hi⟩⟩
  exact (r.big C c).not_ge ((Set.ncard_le_ncard sub).trans
    ((coordinateCount _ _ _).trans (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (by decide) rank))))

theorem countReserved : CountReserved := by
  intro E _ U P D d h thin r
  let W := center (dual U) D
  refine le_trans ?_ (thin D)
  refine (r.toPieces.rank_bound W (thick W h) ?_).trans (Linking.mono W Set.inter_subset_left)
  intro C c
  obtain ⟨e,he⟩ := r.meets c
  have dis : Disjoint C D := r.off.symm.mono_left (Set.subset_sUnion_of_mem c)
  have dep := (Dep.free_iff dis).mpr (r.circuit C c).dependency
  have word := dep.word
  rw [free,dual_dual] at word
  exact ⟨e,he,word⟩

end GroupOptimization.GeneralDeltaIP.Grid
