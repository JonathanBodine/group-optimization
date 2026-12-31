import GeneralDeltaIP.Cap.CutDeterminant

/-!
# The integer multiplier across a cut

Taking a gcd in each index of the determinant product leaves exactly the
product of the two contents. This yields a positive *integer* multiplier
for all normalized minors on the cut. Any common divisor of these minors
divides the multiplier too, which is useful for binary rank loss.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Binary Finset

variable {ι : Type} [Fintype ι] {r p q : ℕ} {S : Set ι}
variable [Fintype S] [Fintype ↥(Sᶜ : Set ι)]
variable {L : Submodule ℚ (ι → ℚ)}
variable {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin p) ↥(Sᶜ : Set ι) ℤ}
variable {C : Matrix (Fin q) S ℤ}

private theorem dvd_mul_content {a d : ℕ} (h : ∀ I, d ∣ a * magnitude A I) :
    d ∣ a * content A := by
  have he : d ∣ univ.gcd (fun I ↦ a * magnitude A I) :=
    Finset.dvd_gcd fun I _ ↦ h I
  simpa only [content, Finset.gcd_mul_left, normalize_eq] using he

/-- The same integer works for all column lists, even those giving zero
determinants. A known common divisor `d` can be factored out of it. -/
theorem Presents.normalized_cut_multiple (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) (e : (Fin p ⊕ Fin q) ≃ Fin r)
    {d : ℕ} (hd : ∀ I J, d ∣ normalized A (cutList (S := S) e I J)) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ ∀ I J,
      normalized A (cutList e I J) = m * normalized B I * normalized C J := by
  obtain ⟨a, b, ha, hb, h⟩ := hA.cut_scale hB hC e
  have hdvd : a * content A * d ∣ b * (content B * content C) := by
    rw [← mul_assoc]
    apply dvd_mul_content
    intro J
    rw [mul_right_comm b]
    apply dvd_mul_content
    intro I
    rw [mul_right_comm b, mul_assoc b, ← h, ← content_mul_normalized A, ← mul_assoc a]
    exact mul_dvd_mul_left _ (hd I J)
  obtain ⟨k, hk⟩ := hdvd
  rw [mul_assoc (a * content A)] at hk
  have hpos : 0 < d * k := Nat.pos_of_ne_zero (right_ne_zero_of_mul
    (hk ▸ (Nat.mul_pos hb (Nat.mul_pos hB.content_pos hC.content_pos)).ne'))
  refine ⟨d * k, hpos, dvd_mul_right _ _, fun I J ↦ ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hA.content_pos)
  calc
    a * content A * normalized A (cutList e I J)
        = b * (magnitude B I * magnitude C J) := by
            rw [mul_assoc, content_mul_normalized, h]
    _ = b * (content B * content C) * (normalized B I * normalized C J) := by
          rw [← content_mul_normalized B, ← content_mul_normalized C]
          ac_rfl
    _ = _ := by rw [hk]; ac_rfl

theorem Presents.normalized_cut (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) (e : (Fin p ⊕ Fin q) ≃ Fin r) :
    ∃ m : ℕ, 0 < m ∧ ∀ I J,
      normalized A (cutList e I J) = m * normalized B I * normalized C J := by
  obtain ⟨m, hm, _, hs⟩ := hA.normalized_cut_multiple hB hC e (fun _ _ ↦ one_dvd _)
  exact ⟨m, hm, hs⟩

end GroupOptimization.GeneralDeltaIP.Cap
