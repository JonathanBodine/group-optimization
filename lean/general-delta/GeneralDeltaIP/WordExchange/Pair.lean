import GeneralDeltaIP.WordExchange.Swap

/-! # Rounding on two oppositely signed parts

The fractional word has magnitude 1/J on both parts. Its signed gain
is the difference of the two gains divided by J.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Exchange

open Matrix Finset

variable {N h r m L J : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {f : Fin m → Fin N → ℤ} {i j : Fin m} {ε : ℝ} {p : Fin r → ℤ}

def signs (i j t : Fin m) : ℤ := (if t = i then 1 else 0) - (if t = j then 1 else 0)

theorem signs_card (i j : Fin m) :
    (univ.filter (fun t ↦ signs i j t ≠ 0)).card ≤ 2 := by
  have h : univ.filter (fun t ↦ signs i j t ≠ 0) ⊆ {i,j} := by
    intro t ht
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact (mem_filter.mp ht).2 (by simp [signs,hn.1,hn.2])
  exact (card_le_card h).trans (card_le_two ..)

theorem signed_pair (i j : Fin m) (f : Fin m → Fin N → ℤ) :
    SignedUnion f (signs i j) = f i - f j := by
  simp [SignedUnion,signs,sub_smul,ite_smul,sum_sub_distrib]

theorem read_pair (i j : Fin m) (v : Fin m → Fin r → ℤ) (b : ℝ) :
    (∑ t, (b * (signs i j t : ℝ)) • realGain (v t)) =
      b • realGain (v i - v j) := by
  have sub : realGain (v i - v j) = realGain (v i) - realGain (v j) := by
    ext
    simp [realGain]
  simp [sub,signs,mul_sub,sub_smul,smul_sub,mul_ite,ite_smul,sum_sub_distrib]

theorem pair (round : OnParts T W f 2 L ε) (hj : 0 < J)
    (small : 1 / (J : ℝ) ≤ ε)
    (gain : readings W f i - readings W f j = (J : ℤ) • ((L : ℤ) • p)) :
    ∃ u : Fin N → ℤ, T *ᵥ u = 0 ∧ W *ᵥ u = (L : ℤ) • p ∧
      ∀ l, min 0 ((f i - f j) l) ≤ u l ∧ u l ≤ max 0 ((f i - f j) l) := by
  have hs (t) : -1 ≤ signs i j t ∧ signs i j t ≤ 1 := by
    unfold signs
    split_ifs <;> decide
  have he : (∑ t, (1 / (J : ℝ) * (signs i j t : ℝ)) • realGain (readings W f t)) =
      (L : ℝ) • realGain p := by
    rw [read_pair,gain]
    ext
    simp only [realGain,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
    field_simp
  simpa only [signed_pair] using round (signs i j) (fun _ ↦ 1 / (J : ℝ)) p hs (signs_card i j)
    (fun _ ↦ ⟨by positivity,small⟩) he

end GroupOptimization.GeneralDeltaIP.Gain.Exchange
