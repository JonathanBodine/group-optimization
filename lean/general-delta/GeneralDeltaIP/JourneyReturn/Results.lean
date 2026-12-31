import GeneralDeltaChallenges.JourneyOrder
import GeneralDeltaIP.WallGraphTravel.Results

/-! # Height growth between distinct rings and straddling on a return -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open WallGraph Traversal

private theorem nondecreasing (rising : Rising) {E V I : Type} {a b : E → V}
    {p : I → V} {Y : Set V} {Q : Family a b p Y} {H : V → V → Prop} {u v : V → ℤ}
    (height : Heights Q H u v) (x : I) : Monotone (u ∘ (Q.line x).pos) := by
  intro i j le
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (height.node _).trans (rising height x i j lt)

theorem paidOf (rising : Rising) : Paid := by
  intro E V I k a b p Y R Q u v nest height i j x l r lr li rj ne
  by_contra no
  have mono := nondecreasing rising height x
  have stay (s : Fin ((Q.line x).n+1)) (ls : l ≤ s) (sr : s ≤ r) :
      (Q.line x).pos s ∈ R i := by
    induction s using Fin.induction with
    | zero =>
      rwa [← show l = 0 from le_antisymm ls (Fin.zero_le _)]
    | succ s ih =>
      by_cases eq : l = s.succ
      · rwa [← eq]
      have prev : l ≤ s.castSucc := by
        have h := Fin.lt_def.mp (lt_of_le_of_ne ls eq)
        rw [Fin.val_succ] at h
        exact Fin.le_def.mpr (Nat.le_of_lt_succ h)
      have old := ih prev (Fin.castSucc_lt_succ.le.trans sr)
      have shared : same R ((Q.line x).pos s.castSucc) ((Q.line x).pos s.succ) := by
        by_contra diff
        exact no (((mono prev).trans (height.node _)).trans_lt
          (((height.step x s).2 diff).trans_le (mono sr)))
      obtain ⟨t,ht,hs⟩ := shared
      have eqt : i = t := by_contra fun it ↦ Set.disjoint_left.mp (nest.apart it) old ht
      exact eqt.symm ▸ hs
  exact Set.disjoint_left.mp (nest.apart ne) (stay r lr le_rfl) rj

theorem returnOf (paid : Paid) (rising : Rising) : Journey.Return := by
  intro E V I k a b p Y R Q u v nest height i j x l r lr lj ri z iz zj
  have walk := (Q.line x).walk
  have left := traceWalk a b Set.univ _ _ walk 0 l (Fin.zero_le _)
  have right := traceWalk a b Set.univ _ _ walk l r lr
  obtain ⟨_,early,s,hs,rfl⟩ := nest.through z _ left
    (.inl ⟨p x, Set.mem_range_self x, 0, ⟨le_rfl,Fin.zero_le _⟩, Q.start x⟩)
    (.inr ⟨j,zj,_,lj,l,⟨Fin.zero_le _,le_rfl⟩,rfl⟩)
  obtain ⟨_,late,t,ht,rfl⟩ := nest.through z _ right
    (.inr ⟨i,iz,_,ri,r,⟨lr,le_rfl⟩,rfl⟩)
    (.inr ⟨j,zj,_,lj,l,⟨le_rfl,lr⟩,rfl⟩)
  exact ⟨⟨_,early,paid nest height z j x s l hs.2 early lj zj.ne⟩,
    ⟨_,late,((nondecreasing rising height x) ht.1).trans (height.node _)⟩⟩

end GroupOptimization.GeneralDeltaIP.Journey
