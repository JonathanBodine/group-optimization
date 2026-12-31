import GeneralDeltaChallenges.PrefixRank

/-! # Correcting the adjacent differences of every row at once -/

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

theorem jointOf (recov : Recover) (missing : Missing) (twice : Two) : Joint := by
  intro J _ n k f A contains fam closedA corr
  let B := {i : Fin n | ¬ witnessed A i.castSucc i.succ}
  refine ⟨B, missing A fam closedA (recov f A contains corr), ?_⟩
  obtain ⟨V, rank, fits⟩ := corr
  refine ⟨V.map (adjacent n), (Submodule.finrank_map_le _ _).trans rank, ?_⟩
  intro j _
  obtain ⟨v, hv, good⟩ := fits j
  refine ⟨adjacent n v, Submodule.mem_map_of_mem hv, ?_⟩
  rw [Function.comp_apply, ← map_sub]
  refine le_trans (Set.ncard_le_ncard ?_) (twice A fam _ good)
  rintro i ⟨hit, outside⟩
  refine ⟨not_not.mp outside, ?_⟩
  change (f j - v) i.castSucc + (f j - v) i.succ ≠ 0 at hit
  intro eq
  exact hit (by rw [eq,CharTwo.add_self_eq_zero])

theorem withPrefixesOf (res : Restrict) (joint : Joint) (ext : Extra) : WithPrefixes := by
  intro I J _ _ n k f p contains cost
  obtain ⟨A, fam, closedA, corr⟩ := res f p k cost
  obtain ⟨B, bound, limited⟩ := joint _ A contains fam closedA corr
  obtain ⟨V, rank, fits⟩ := ext _ B k limited
  exact ⟨V, rank.trans (Nat.add_le_add_left bound k), fits⟩

end GroupOptimization.GeneralDeltaIP.PrefixTest
