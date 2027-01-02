import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.BoundedSiteCountHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

namespace UniqueMinor

open Shared

variable {n h : ℕ} {S T : Type} [Fintype S] [Fintype T]

private theorem horizontalBreaks (M : Mates.Matching n) :
    (Mates.breaks M).ncard ≤ (brokenAdjacencies M.mate).ncard + 4 := by
  let src : Fin n × Bool → Terminal (n+1) :=
    fun u ↦ (if u.2 then u.1.succ else u.1.castSucc,u.2)
  let dst : Fin n × Bool → Terminal (n+1) :=
    fun u ↦ (if u.2 then u.1.castSucc else u.1.succ,u.2)
  have inj : Injective src := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    cases b <;> cases c <;> simp [src,Fin.ext_iff] at eq ⊢ <;> omega
  let ends := pathEnds n
  have few : ends.ncard ≤ 4 := pathEnds_card
  have sub : src '' Mates.breaks M ⊆ brokenAdjacencies M.mate ∪ M.mate '' ends := by
    rintro _ ⟨⟨i,b⟩,br,rfl⟩
    by_cases split : Follows (M.mate (src (i,b))) (M.mate (dst (i,b))) ∨
        Follows (M.mate (dst (i,b))) (M.mate (src (i,b)))
    · have edge := follows_or_end split
      rcases edge with same|endpt
      · apply False.elim
        apply br
        cases b
        · exact same
        exact ⟨same.1.symm,same.2.symm⟩
      right
      refine ⟨_,?_,M.twice _⟩
      generalize M.mate (src (i,b)) = w at endpt ⊢
      rcases w with ⟨j,c⟩
      cases c <;> simp [ends,pathEnds] at endpt ⊢ <;> tauto
    left
    refine ⟨dst (i,b),?_,split⟩
    unfold Follows
    rw [Nat.mod_eq_of_lt]
    all_goals cases b <;> simp [src,dst,cyclicIndex] <;> omega
  rw [← Set.ncard_image_of_injective (Mates.breaks M) inj]
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left ((Set.ncard_image_le (Set.toFinite _)).trans few) _))

end UniqueMinor

/-- Lemma D.38 (Bounded site count). Bounded codimension of equality on the matched
terminals at z = 0 and boundedly many broken cyclic adjacencies give a uniform site bound. -/
theorem boundedSiteCount (a h : ℕ) :
    ∃ n₀ : ℕ, ∀ {n : ℕ} {S T : Type} [Fintype S] [Fintype T] (P : PathData n S T)
      (ι : Terminal n → Terminal n), AdmissiblePath h P → PerfectMatching ι →
      MatchedCodimension P ι a → (brokenAdjacencies ι).ncard ≤ a → n ≤ n₀ := by
  obtain ⟨r,bound⟩ := Shared.Mates.endpointBound (S := Fin h) (T := Fin h)
    (max (a+4) (2^a))
  refine ⟨r+1,?_⟩
  intro n S T _ _ P ι good perfect codim broken
  cases n with
  | zero => exact Nat.zero_le _
  | succ d =>
    obtain ⟨Q,path,valid,base,_⟩ := numberedPath P good
    let M : Shared.Mates.Matching d := ⟨ι,perfect.1,perfect.2⟩
    apply Nat.succ_le_succ
    exact bound Q M path valid
      ((horizontalBreaks M).trans ((Nat.add_le_add_right broken 4).trans (le_max_left ..)))
      (((discrepancyCount P M Q base).mp codim).trans (le_max_right ..))

end GroupOptimization.DeltaModularIP
end
