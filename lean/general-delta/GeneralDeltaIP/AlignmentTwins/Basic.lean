import GeneralDeltaChallenges.AlignmentTwins

/-! # Contacts of a carried column survive replacement of a line site -/

namespace GroupOptimization.GeneralDeltaIP.Alignment

open Timed GroupOptimization.GeneralDeltaIP.Cross

theorem secondOf (ns : NoSingleton) : Second := by
  rintro R C S T A loc p q path c ⟨u,v,other,b,rfl⟩ i hit
  by_contra neither
  apply ns A loc p q u v path other b i
  intro j
  refine ⟨fun hj ↦ ?_, fun eq ↦ eq.symm ▸ hit⟩
  have near := abs_le.mp (loc.bound p q path (v b) j i hj hit)
  rcases (show j = i-1 ∨ j = i ∨ j = i+1 by omega) with rfl | eq | rfl
  · exact (neither (.inl hj)).elim
  · exact eq
  · exact (neither (.inr hj)).elim

private theorem transferHit (second : Second) {R C S T : Type} {A : Data R C S T}
    (loc : Local A) {p u : ℤ → R} {q : ℤ → C} (path : line A p q) (other : line A u q)
    {i : ℤ} (agree : ∀ j, j ≠ i → p j = u j) {c : C} (hc : carried A c)
    (hit : A.jump (p i) c = 1) : A.jump (u i) c = 1 := by
  obtain ⟨j,ne,hj⟩ : ∃ j, j ≠ i ∧ A.jump (p j) c = 1 := by
    rcases second A loc p q path c hc i hit with h | h
    · exact ⟨i-1,by omega,h⟩
    · exact ⟨i+1,by omega,h⟩
  have near := abs_le.mp (loc.bound p q path c j i hj hit)
  rw [agree j ne] at hj
  have returnHit (k : ℤ) (adj : k = j-1 ∨ k = j+1) (hk : A.jump (u k) c = 1) :
      A.jump (u i) c = 1 := by
    by_cases eq : k = i
    · exact eq ▸ hk
    rw [← agree k eq] at hk
    have close := abs_le.mp (loc.bound p q path c k i hk hit)
    omega
  rcases second A loc u q other c hc j hj with h | h
  · exact returnHit _ (.inl rfl) h
  · exact returnHit _ (.inr rfl) h

theorem twinsOf (ns : NoSingleton) (subRow : Substitute) : Twins := by
  intro R C S T A loc p q path r i cover c hc
  have other := (subRow A p q path loc.across r i cover).1
  have agree (j) (ne : j ≠ i) : replace p i r j = p j := ite_eq_right ne
  have same : A.jump (replace p i r i) c = 1 ↔ A.jump (p i) c = 1 :=
    ⟨transferHit (secondOf ns) loc other path agree hc,
      transferHit (secondOf ns) loc path other (fun j ne ↦ (agree j ne).symm) hc⟩
  rw [show replace p i r i = r from ite_eq_left rfl] at same
  exact (by decide : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b) _ _ same

end GroupOptimization.GeneralDeltaIP.Alignment
