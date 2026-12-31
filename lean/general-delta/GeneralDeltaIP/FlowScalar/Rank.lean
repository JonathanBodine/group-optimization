import GeneralDeltaChallenges.FlowScalarMesh
import GeneralDeltaIP.FlowScalar.Array

/-! # Canonical corner heights for arbitrary boundary data -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

variable {p m k : ℕ} {S : Finset ℕ} {H : Height}

theorem rank_step (S : Finset ℕ) (k : ℕ) :
    rank S (k+1) = rank S k + if k ∈ S then 1 else 0 := by
  by_cases h : k ∈ S
  · have e : S ∩ range (k+1) = insert k (S ∩ range k) := by
      ext i
      by_cases hi : i = k
      · simp [hi,h]
      simp [hi,range_add_one]
    simp [rank,e,h]
  have e : S ∩ range (k+1) = S ∩ range k := by
    ext i
    by_cases hi : i = k
    · simp [hi,h]
    simp [hi,range_add_one]
  simp [rank,e,h]

theorem rank_delta (S : Finset ℕ) (k : ℕ) :
    rank S k ≤ rank S (k+1) ∧ rank S (k+1) ≤ rank S k + 1 := by
  rw [rank_step]
  split <;> omega

theorem rank_end (h : Slots p m S) (g : p+m ≤ k) : rank S k = p := by
  have sub := h.1.trans (range_mono g)
  rw [rank,inter_eq_left.mpr sub,h.2]

private theorem rank_le (h : Slots p m S) (k : ℕ) : rank S k ≤ min p k := by
  have a := card_le_card (inter_subset_left (s₁ := S) (s₂ := range k))
  have b := card_le_card (inter_subset_right (s₁ := S) (s₂ := range k))
  rw [h.2] at a
  rw [card_range] at b
  unfold rank
  exact_mod_cast le_min a b

def canonical (p : ℕ) (S : Finset ℕ) (r a : ℕ) : ℤ :=
  max 0 (((p-r:ℕ) : ℤ) - rank S (p-r+a))

theorem canonical_admissible (h : Slots p m S) : Admissible p m S (canonical p S) := by
  have outside (r a) (g : p ≤ r ∨ m ≤ a) : canonical p S r a = 0 := by
    unfold canonical
    rcases g with g | g
    · rw [Nat.sub_eq_zero_of_le g]
      simp [rank]
    induction r with
    | zero => rw [rank_end h (by omega)]; omega
    | succ r ih =>
      by_cases hr : p ≤ r+1
      · rw [Nat.sub_eq_zero_of_le hr]
        simp [rank]
      have := rank_delta S (p-(r+1)+a)
      rw [show p-(r+1)+a+1 = p-r+a by omega] at this
      exact max_eq_left (by omega)
  refine ⟨outside,?_,?_,?_⟩
  · intro r a
    by_cases hr : p ≤ r
    · simp [outside r a (.inl hr),outside (r+1) a (.inl (by omega)),
        outside r (a+1) (.inl hr),outside (r+1) (a+1) (.inl (by omega)),Bit]
    have h₁ := rank_delta S (p-(r+1)+a)
    have h₂ := rank_delta S (p-r+a)
    rw [show p-(r+1)+a+1 = p-r+a by omega] at h₁
    simp only [canonical,Bit,← Nat.add_assoc,show p-(r+1)+a+1 = p-r+a by omega]
    omega
  · intro r hr
    have := rank_le h (p-r)
    simp only [canonical,rim,Nat.add_zero]
    omega
  intro a ha
  have := rank_le h (p+a)
  simp only [canonical,rim,Nat.sub_zero]
  omega

end GroupOptimization.GeneralDeltaIP.FlowScalar
