import GeneralDeltaChallenges.JourneyPosts
import GeneralDeltaIP.WallGraphTravel.Results

/-! # Cutting the roads after their last visits to successive rings -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open WallGraph

theorem radial : Radial := by
  intro E V I h a b p Y Q R meet proper
  have finalVisit (i : I) (j : Fin (h+1)) :
      ∃ l, (Q.line i).pos l ∈ R j ∧ ∀ k, (Q.line i).pos k ∈ R j → k ≤ l := by
    obtain ⟨_,mem,k,rfl⟩ := meet i j
    exact Set.exists_max_image {l | (Q.line i).pos l ∈ R j} id (Set.toFinite _) ⟨k,mem⟩
  choose last hit upper using finalVisit
  have ordered (i : I) : StrictMono (last i) :=
    fun j k lt ↦ proper j k lt i _ _ (hit i j) (hit i k)
  let edge (i : I) (j : Fin h) : Fin (Q.line i).n :=
    ⟨(last i j.castSucc).val,by
      have lt := ordered i (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      omega⟩
  have index (i : I) (j : Fin h) : (edge i j).castSucc = last i j.castSucc := rfl
  let first (i : I) : Fin (h+1) → Fin ((Q.line i).n+1) :=
    Fin.cases 0 (fun j ↦ (edge i j).succ)
  have next (i : I) (j : Fin h) : first i j.succ = (edge i j).succ := Fin.cases_succ ..
  have lower (i : I) (j : Fin (h+1)) (k) (mem : (Q.line i).pos k ∈ R j) :
      first i j ≤ k := by
    cases j using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ j =>
      rw [next]
      exact Nat.succ_le_of_lt (proper j.castSucc j.succ Fin.castSucc_lt_succ
        i _ _ (hit i j.castSucc) mem)
  have interval (i : I) (j : Fin (h+1)) := lower i j _ (hit i j)
  have gap (i : I) (j k : Fin (h+1)) (lt : j < k) : last i j < first i k := by
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero j lt).elim
    | succ k =>
      rw [next]
      have prev : j ≤ k.castSucc := Nat.le_of_lt_succ lt
      have lt : (edge i k).castSucc < (edge i k).succ := Fin.castSucc_lt_succ
      exact ((ordered i).monotone prev).trans_lt lt
  let A (j : Fin (h+1)) (i : I) := (Q.line i).pos '' Set.Icc (first i j) (last i j)
  have atLast (j : Fin (h+1)) (i : I) : (Q.line i).pos (last i j) ∈ A j i :=
    ⟨_,⟨interval i j,le_rfl⟩,rfl⟩
  refine ⟨A,?_,?_,?_,fun j i ↦ ⟨_,atLast j i⟩,?_,?_,?_⟩
  · intro i
    exact ⟨0,⟨le_rfl,Fin.zero_le _⟩,Q.start i⟩
  · rintro j i _ ⟨k,_,rfl⟩
    exact ⟨k,rfl⟩
  · rintro j i _ ⟨mem,k,rfl⟩
    exact ⟨k,⟨lower i j k mem,upper i j k mem⟩,rfl⟩
  · intro j i
    exact traceWalk a b Set.univ _ _ (Q.line i).walk _ _ (interval i j)
  · intro i j k ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨l,hl,rfl⟩ ⟨r,hr,eq⟩
    obtain rfl := (Q.line i).walk.1 eq
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (gap i j k lt).not_ge (hr.1.trans hl.2)
    exact (gap i k j gt).not_ge (hl.1.trans hr.2)
  intro j i
  refine ⟨_,atLast j.castSucc i,_,⟨first i j.succ,⟨le_rfl,interval i j.succ⟩,rfl⟩,?_⟩
  rw [next,← index]
  exact (Q.line i).walk.2 (edge i j)

end GroupOptimization.GeneralDeltaIP.Journey
