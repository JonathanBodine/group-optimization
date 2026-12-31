import GeneralDeltaChallenges.WordParts

/-! # Exchanging positions between two parts of a word

Moving a signed word from one part to another preserves the total.
Nonnegativity then implies the binary constraint coordinatewise.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Exchange

open Matrix Finset

variable {N h r m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {z u : Fin N → ℤ} {f : Fin m → Fin N → ℤ} {i j : Fin m}

def move (i j : Fin m) (u : Fin N → ℤ) (f : Fin m → Fin N → ℤ) (t : Fin m) :
    Fin N → ℤ := f t - (if t = i then u else 0) + (if t = j then u else 0)

theorem total (i j : Fin m) (u : Fin N → ℤ) (f : Fin m → Fin N → ℤ) :
    ∑ t, move i j u f t = ∑ t, f t := by
  simp [move,sum_add_distrib,sum_sub_distrib]

theorem account (ij : i ≠ j) (u : Fin N → ℤ) (f : Fin m → Fin N → ℤ) (φ : (Fin N → ℤ) → ℤ) :
    ∑ t, φ (move i j u f t) = ∑ t, φ (f t) +
      (φ (f i - u) - φ (f i)) + (φ (f j + u) - φ (f j)) := by
  have part (t : Fin m) : φ (move i j u f t) = φ (f t) +
      (if t = i then φ (f i - u) - φ (f i) else 0) +
      (if t = j then φ (f j + u) - φ (f j) else 0) := by
    by_cases hi : t = i
    · subst t
      simp [move,ij]
    by_cases hj : t = j
    · subst t
      simp [move,ij.symm]
    simp [move,hi,hj]
  simp_rw [part]
  simp [sum_add_distrib]

theorem exchange (ij : i ≠ j) (hz : ∀ l, z l = 0 ∨ z l = 1)
    (hf : Partition T z f) (ht : T *ᵥ u = 0)
    (h₁ : W *ᵥ f i - W *ᵥ u ≠ 0) (h₂ : W *ᵥ f j + W *ᵥ u ≠ 0)
    (box : ∀ l, min 0 ((f i - f j) l) ≤ u l ∧ u l ≤ max 0 ((f i - f j) l)) :
    Partition T z (move i j u f) := by
  have sum := (total i j u f).trans hf.total
  have pos (t : Fin m) (l : Fin N) : 0 ≤ move i j u f t l := by
    have hl := box l
    simp only [Pi.sub_apply] at hl
    have hi := hf.binary i l
    have hj := hf.binary j l
    by_cases e : t = i
    · subst t
      simp only [move,ite_true,ite_eq_right ij,add_zero,Pi.sub_apply]
      omega
    by_cases e' : t = j
    · subst t
      simp only [move,ite_eq_right ij.symm,ite_true,sub_zero,Pi.add_apply]
      omega
    simpa [move,e,e'] using (show 0 ≤ f t l by have := hf.binary t l; omega)
  refine ⟨?_,?_,?_,sum⟩
  · intro t l
    have hle : move i j u f t l ≤ z l := by
      rw [← sum,Finset.sum_apply]
      exact single_le_sum (fun t _ ↦ pos t l) (mem_univ t)
    have := pos t l
    have := hz l
    omega
  · intro t
    simp only [move,mulVec_add,mulVec_sub,hf.ker]
    split_ifs <;> simp [ht]
  intro t
  by_cases e : t = i
  · subst t
    intro he
    exact h₁ (by rw [← mulVec_sub,show f i - u = 0 by simpa [move,ij] using he,mulVec_zero])
  by_cases e' : t = j
  · subst t
    intro he
    exact h₂ (by rw [← mulVec_add,show f j + u = 0 by simpa [move,ij.symm] using he,mulVec_zero])
  simpa [move,e,e'] using hf.nonempty t

end GroupOptimization.GeneralDeltaIP.Gain.Exchange
