import GeneralDeltaIP.MatrixPorts.Words
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Extract

/-!
# Extracting a ternary word after combining transfers

When many terms use the same coordinate their sum may no longer be
ternary. The sign of any nonzero sum occurs among the terms. A paid
term cannot cancel, so use Paper II's conformal extraction at that
coordinate to keep a paid term in the resulting word.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

open Finset Matrix

namespace Rules

variable {a c r : ℕ} {U : Rules a} {e : Fin c ≃ U.Token}
    {A : Matrix (Fin r) (Fin a) ℤ} {S R : Finset (Fin c)}

open GroupConstrainedIP.Traces

private theorem piece_term (u : Fin a → ℤ) (bound : ∀ i, |u i| ≤ 1)
    {z : ℤ} (piece : Piece ((∑ i, u i : ℤ) : ℝ) z) :
    z = 0 ∨ ∃ i, z = u i := by
  rcases piece with h | ⟨rfl, hp⟩ | ⟨rfl, hn⟩
  · exact Or.inl h
  · right
    by_contra! h
    have he : ∑ i, u i ≤ 0 := sum_nonpos fun i _ ↦ by
      have := abs_le.mp (bound i)
      have := h i
      omega
    exact hp.not_ge (by exact_mod_cast he)
  · right
    by_contra! h
    have he : 0 ≤ ∑ i, u i := sum_nonneg fun i _ ↦ by
      have := abs_le.mp (bound i)
      have := h i
      omega
    exact hn.not_ge (by exact_mod_cast he)

private theorem uncancelled {j : Fin a} (u : Fin a → ℤ) (ok : ∀ i, U.ok j (u i))
    {i : Fin a} (paid : ¬ U.ok j (-u i)) : ∑ t, u t ≠ 0 := by
  intro zero
  have sum (s : Finset (Fin a)) : U.ok j (∑ t ∈ s, u t) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact U.zero _
    | @insert t s ht ih => rw [sum_insert ht]; exact U.add _ _ _ (ok t) ih
  have h := sum (univ.erase i)
  rw [sum_erase_eq_sub (mem_univ i), zero, zero_sub] at h
  exact paid h

theorem collect (tu : A.IsTotallyUnimodular) (w : Fin a → Fin a → ℤ)
    (ker : A *ᵥ (∑ i, w i) = 0) (fits : ∀ i j, Fits e S j (w i j))
    (paid : ∃ i j, ¬ U.ok j (-w i j)) : Admits A e S := by
  obtain ⟨i, j, hj⟩ := paid
  let v := ∑ t, w t
  have nz : v j ≠ 0 := by
    unfold v
    rw [Finset.sum_apply]
    exact uncancelled (fun t ↦ w t j) (fun t ↦ (fits t j).2.1) (i := i) hj
  have cast : Circuits.realMat A *ᵥ (fun t ↦ (v t : ℝ)) = 0 := by
    funext t
    rw [real_M, show A *ᵥ v = 0 from ker]
    simp
  obtain ⟨z, hz, ne, piece⟩ := hit tu cast j (by exact_mod_cast nz)
  have fit (l) : Fits e S l (z l) := by
    have pl := piece l
    unfold v at pl
    rw [Finset.sum_apply] at pl
    rcases piece_term (fun t ↦ w t l) (fun t ↦ (fits t l).1) pl with h | ⟨t, h⟩
    · rw [h]
      exact fits_zero e S l
    · rw [h]
      exact fits t l
  have cost : U.Cost j (w i j) := ⟨(fits i j).1, (fits i j).2.1, hj⟩
  have eq := cost.unique (fit j).1 (fit j).2.1 ne
  exact ⟨z, hz, fit, j, by rwa [eq]⟩

end Rules

end GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts
