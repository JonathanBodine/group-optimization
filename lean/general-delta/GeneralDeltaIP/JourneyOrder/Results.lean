import GeneralDeltaChallenges.JourneyOrder

/-! # Sampling rings with more intervening levels than paths -/

namespace GroupOptimization.GeneralDeltaIP.Journey

theorem orderedOf (pick : Choose) (count : Count) (back : Journey.Return) : Ordered := by
  intro E V _ k d t a b p Y R nest paths room
  obtain ⟨Q,u,v,ht⟩ := pick a b p Y (same R) paths
  let s (i : Fin t) : Fin k :=
    ⟨(d+2)*i.val,(Nat.mul_lt_mul_of_pos_left i.isLt (by omega : 0 < d+2)).trans_le room⟩
  have inc : StrictMono s := by
    intro i j lt
    exact Nat.mul_lt_mul_of_pos_left lt (by omega : 0 < d+2)
  refine ⟨Q,OrderEmbedding.ofStrictMono s inc,?_⟩
  intro i j lt x l r hl hr
  by_contra! rev
  have span : (s i).val + (d+2) ≤ (s j).val := by
    have h := Nat.mul_le_mul_left (d+2) (show i.val + 1 ≤ j.val from lt)
    rwa [Nat.mul_add,Nat.mul_one] at h
  let mid (a : Fin (d+1)) : Fin k := ⟨(s i).val + a.val + 1,by have := (s j).isLt; omega⟩
  have inj : Function.Injective mid := by
    intro a b eq
    have h := congrArg Fin.val eq
    simp only [mid] at h
    omega
  have sub : Set.range mid ⊆ {z | straddles (R z) u v (u ((Q.line x).pos r))} := by
    rintro _ ⟨a,rfl⟩
    apply back nest ht (s i) (s j) x r l rev hr hl
    · change (s i).val < (s i).val + a.val + 1
      omega
    change (s i).val + a.val + 1 < (s j).val
    omega
  have bound := (Set.ncard_le_ncard sub).trans (count nest ht _)
  rw [Set.ncard_range_of_injective inj,Nat.card_fin,Fintype.card_fin] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Journey
