import GeneralDeltaChallenges.PrefixRank

/-! # Restricting laminar corrections and recovering the prefix templates -/

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Relations PairRepair
open scoped Classical

theorem restrictRows : Restrict := by
  rintro I J K _ _ _ f p k ⟨g, lam, rank⟩
  let A : Set (Bits K) := {x | ∃ j b, x = fun t ↦ g j (p t) + b}
  refine ⟨A, ?_, ?_, ?_⟩
  · rintro _ ⟨i, a, rfl⟩ _ ⟨j, b, rfl⟩ full
    have four (u v : ZMod 2) : ∃ t, g i t = u ∧ g j t = v := by
      obtain ⟨t, first, second⟩ := full (u+a) (v+b)
      exact ⟨p t, add_right_cancel first, add_right_cancel second⟩
    rcases lam i trivial j trivial with sub | sub | dis
    · obtain ⟨t, one, zero⟩ := four 1 0
      exact sub (show t ∈ Function.support (g i) by simp [Function.mem_support, one]) zero
    · obtain ⟨t, zero, one⟩ := four 0 1
      exact sub (show t ∈ Function.support (g j) by simp [Function.mem_support, one]) zero
    · obtain ⟨t, first, second⟩ := four 1 1
      exact Set.disjoint_left.mp dis
        (show t ∈ Function.support (g i) by simp [Function.mem_support, first])
        (by simp [Function.mem_support, second])
  · rintro _ ⟨i,a,rfl⟩ b
    exact ⟨i, a+b, funext fun _ ↦ add_assoc _ _ _⟩
  · let V := rows (f-g) Set.univ
    refine ⟨V.map (Replication.read (ZMod 2) p), (Submodule.finrank_map_le _ _).trans rank, ?_⟩
    intro j
    have mem : (f-g) j ∈ V := Submodule.subset_span ⟨j, trivial, rfl⟩
    refine ⟨(f-g) j ∘ p, ⟨_, mem, rfl⟩, j, 0, ?_⟩
    funext i
    simp

theorem recover : Recover := by
  rintro J n k f A all ⟨V, rank, rows⟩
  have size : Fintype.card V ≤ 2^k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  refine ⟨V, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact size
  intro c
  obtain ⟨j, eq⟩ := all c
  obtain ⟨y, mem, hy⟩ := rows j
  exact ⟨-y, V.neg_mem mem, by rw [← eq, ← sub_eq_add_neg]; exact hy⟩

end GroupOptimization.GeneralDeltaIP.PrefixTest
