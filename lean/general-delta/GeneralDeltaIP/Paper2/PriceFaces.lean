import GeneralDeltaIP.Paper2.PriceMachine

/-! # From direction signs to the entire maximizing face, including all ties -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Prices

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n B : ℕ}

variable {S : Set (Fin n → ℝ)} {c r : Fin n → ℚ} {u : Fin n → ℤ}

theorem improve (r : Fin n → ℚ) (g : Fin n → ℤ) :
    0 < (fun i ↦ (r i : ℝ)) ⬝ᵥ intVec ℝ g ↔ 0 < r ⬝ᵥ intVec ℚ g := by
  have e : (fun i ↦ (r i : ℝ)) ⬝ᵥ intVec ℝ g = ((r ⬝ᵥ intVec ℚ g : ℚ) : ℝ) := by
    simp [dotProduct,intVec]
  rw [e]
  norm_cast

theorem binary_directions (s : binary S) (hb : 1 ≤ B) : directions S B := by
  intro x hx r hn
  obtain ⟨y,hy,h⟩ : ∃ y ∈ S, (fun i ↦ (r i : ℝ)) ⬝ᵥ x < (fun i ↦ (r i : ℝ)) ⬝ᵥ y := by
    by_contra! h
    exact hn ⟨hx,h⟩
  let z (v : Fin n → ℝ) (i : Fin n) : ℤ := if v i = 0 then 0 else 1
  let g := z y - z x
  have e : intVec ℝ g = y-x := by
    ext i
    rcases s y hy i with a|a <;> rcases s x hx i with b|b <;> norm_num [g,intVec,z,a,b]
  refine ⟨g,fun i ↦ ?_,?_,1,by norm_num,by rw [one_smul,e,add_sub_cancel]; exact hy⟩
  · simp only [g,Pi.sub_apply,z]
    split <;> split <;> norm_num <;> omega
  · rwa [← improve,e,dotProduct_sub,sub_pos]

theorem transfer (a : directions S B)
    (h : ∀ g : Fin n → ℤ, (∀ j, |g j| ≤ (B : ℤ)) →
      0 < c ⬝ᵥ intVec ℚ g → 0 < r ⬝ᵥ intVec ℚ g) :
    face S r ⊆ face S c := by
  intro x hx
  by_contra hn
  obtain ⟨g,hg,hi,t,ht,hs⟩ := a x hx.1 c hn
  have z := hx.2 _ hs
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,add_le_iff_nonpos_right] at z
  exact (mul_pos ht ((improve r g).mpr (h g hg hi))).not_ge z

def cutoff (n B : ℕ) := 2 ^ (n+B.size)

theorem within (g : Fin n → ℤ) (h : ∀ j, |g j| ≤ (B : ℤ)) :
    (∑ j, |g j|) < (cutoff n B : ℤ) := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ h i) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hs : n * B < cutoff n B := by
    rw [cutoff,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self (Nat.size_le.mp le_rfl)
  exact_mod_cast hs

theorem same (a : directions S B) (h : TrimodularIP.Short.SameSigns c u (cutoff n B)) :
    face S c = face S (intVec ℚ u) := by
  have e (g : Fin n → ℤ) (hg : ∀ j, |g j| ≤ (B : ℤ)) :
      0 < intVec ℚ u ⬝ᵥ intVec ℚ g ↔ 0 < c ⬝ᵥ intVec ℚ g := by
    have he : intVec ℚ u ⬝ᵥ intVec ℚ g = ((u ⬝ᵥ g : ℤ) : ℚ) := by
      simp [dotProduct,intVec]
    rw [he,Int.cast_pos,← not_le,← not_le,← sign_nonpos_iff,
      ← sign_nonpos_iff (a := c ⬝ᵥ intVec ℚ g),h g (within g hg)]
  exact Set.Subset.antisymm (transfer a (fun g hg ↦ (e g hg).mp))
    (transfer a (fun g hg ↦ (e g hg).mpr))

end GroupOptimization.GeneralDeltaIP.Paper.S2.Prices
