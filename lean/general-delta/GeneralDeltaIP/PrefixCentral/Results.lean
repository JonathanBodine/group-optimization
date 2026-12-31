import GeneralDeltaChallenges.PrefixRepeated

/-! # The two adjacent changes at the central sampled prefix -/

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Relations

variable {n : ℕ} {A : Set (Bits (Fin (n+1)))} {v : Fin 11 → Fin n}
    {T : Fin 3 → Bits (Fin (n+1))}

private theorem leftValue (s : Sample A v T) (i j : Fin 11) (lt : j < i) :
    row v T i 1 (v j).castSucc = 1 := by
  have gap := s.gap j i lt
  simp [row,initial,s.base,show (v j).val < (v i).val + 1 by omega]

private theorem rightValue (s : Sample A v T) (i j : Fin 11) (lt : i < j) :
    row v T i 1 (v j).castSucc = 0 := by
  have gap := s.gap i j lt
  simp [row,initial,s.base,show ¬(v j).val < (v i).val + 1 by omega]

private theorem successor (fam : family A) (s : Sample A v T) : T 1 (v 5).succ = 0 := by
  by_contra ne
  have one := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ ne
  have lo := s.gap 1 5 (by decide)
  have hi := s.gap 5 9 (by decide)
  apply fam _ (s.mem 1 1) _ (s.mem 9 1)
  intro a b
  have bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl
  · exact ⟨(v 10).castSucc,rightValue s _ _ (by decide),rightValue s _ _ (by decide)⟩
  · exact ⟨(v 5).castSucc,rightValue s _ _ (by decide),leftValue s _ _ (by decide)⟩
  · refine ⟨(v 5).succ, ?_, ?_⟩
    · simp [row,initial,one,show ¬ (v 5).val < (v 1).val by omega]
    · simp [row,initial,one,show (v 5).val < (v 9).val by omega, CharTwo.add_self_eq_zero]
  · exact ⟨(v 0).castSucc,leftValue s _ _ (by decide),leftValue s _ _ (by decide)⟩

private theorem thickCenter (s : Sample A v T) : thick (row v T 5 1) := by
  intro u w
  have pick (a b c : Fin 11) (ab : a < b) (bc : b < c)
      (eq : ∀ j, j = a ∨ j = b ∨ j = c → row v T 5 1 (v j).castSucc = row v T 5 1 u) :
      ∃ i, i ≠ u ∧ i ≠ w ∧ row v T 5 1 i = row v T 5 1 u := by
    have first : (v a).castSucc < (v b).castSucc := Nat.lt_of_succ_lt (s.gap a b ab)
    have second : (v b).castSucc < (v c).castSucc := Nat.lt_of_succ_lt (s.gap b c bc)
    by_cases ha : (v a).castSucc = u ∨ (v a).castSucc = w
    · by_cases hb : (v b).castSucc = u ∨ (v b).castSucc = w
      · exact ⟨(v c).castSucc,by omega,by omega,eq c (.inr (.inr rfl))⟩
      exact ⟨(v b).castSucc,by omega,by omega,eq b (.inr (.inl rfl))⟩
    exact ⟨(v a).castSucc,by omega,by omega,eq a (.inl rfl)⟩
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (row v T 5 1 u) with zero | one
  · apply pick 6 7 8 (by decide) (by decide)
    rintro j (rfl | rfl | rfl) <;> exact (rightValue s _ _ (by decide)).trans zero.symm
  · apply pick 0 1 2 (by decide) (by decide)
    rintro j (rfl | rfl | rfl) <;> exact (leftValue s _ _ (by decide)).trans one.symm

private theorem changeInitial (x : Bits (Fin (n+1))) (i : Fin (n+1)) :
    change (initial n i.val + x) i = initial n (i.val+1) + x := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [change,initial,add_comm]
  · have cmp : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [change,eq,initial,cmp]

theorem centralOf (equal : SameTemplate) : Central := by
  intro n A v T fam s
  have sameT := equal A v T fam s
  refine ⟨row v T 5 1, s.mem 5 1, ?_, thickCenter s, ?_, ?_⟩
  · simp [apart,row,initial,s.base,successor fam s]
  · have flip : change (row v T 5 0) (v 5).castSucc = row v T 5 1 := by
      unfold row
      rw [sameT 0 1]
      exact changeInitial _ (v 5).castSucc
    rw [← flip]
    have twice (x : Bits (Fin (n+1))) (i : Fin (n+1)) : change (change x i) i = x := by
      funext j
      by_cases e : j = i <;> simp [change,e,add_assoc,CharTwo.add_self_eq_zero]
    rw [twice]
    exact s.mem 5 0
  · have flip : change (row v T 5 1) (v 5).succ = row v T 5 2 := by
      unfold row
      rw [sameT 1 2]
      exact changeInitial _ (v 5).succ
    rw [flip]
    exact s.mem 5 2

end GroupOptimization.GeneralDeltaIP.PrefixTest
