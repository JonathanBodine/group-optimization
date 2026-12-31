import GeneralDeltaIP.Bid.Program
import GeneralDeltaIP.Bid.Dual

/-! # Decoding the bid certificate into integral prices and a profit bound -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset Matrix
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
    {w c : V → ℤ} {W : ℤ} {P : Finset V} {S : Fin m → Finset V}

private theorem upper (x : Col V → ℤ) (i : V) :
    ((model w W P c S).A *ᵥ x) (.inl i) = x (.inl i) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, ite_mul]

private theorem lower (x : Col V → ℤ) (i : V) :
    ((model w W P c S).A *ᵥ x) (.inr (.inl i)) = -x (.inl i) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, ite_mul]

private theorem cap (x : Col V → ℤ) (j : Fin m) :
    ((model w W P c S).A *ᵥ x) (.inr (.inr j)) =
      (∑ i ∈ S j, x (.inl i)) - x (.inr ()) := by
  simp [model, mulVec, dotProduct, Fintype.sum_sum_type, entries, ite_mul, sub_eq_add_neg]

private theorem candidate {p : V → ℤ} (price : priced P W p) {k : ℤ}
    (bound : ∀ j, (∑ i ∈ S j, (w+p) i) ≤ k) :
    (model w W P c S).A *ᵥ Sum.elim p (fun _ ↦ k) ≤ (model w W P c S).b := by
  have limits (i) : |p i| ≤ width P W i := by
    by_cases mem : i ∈ P
    · simpa only [width, ite_eq_left mem] using price.2 i
    simp [width, mem, price.1 i mem]
  rintro (i | i | j)
  · rw [upper]
    exact (le_abs_self _).trans (limits i)
  · rw [lower]
    exact (neg_le_abs _).trans (limits i)
  · rw [cap]
    have h := bound j
    simp only [Pi.add_apply, sum_add_distrib] at h
    change (∑ i ∈ S j, p i) - k ≤ -(∑ i ∈ S j, w i)
    omega

theorem priceBound : PriceBound := by
  intro V _ _ m w W P c S Z cert
  refine ⟨cert.pos, ?_, ?_, ?_⟩
  · intro i off
    have up := cert.primal (.inl i)
    have lo := cert.primal (.inr (.inl i))
    rw [upper] at up
    rw [lower] at lo
    simp [model, width, off] at up lo
    exact le_antisymm up lo
  · intro j
    have h := cert.primal (.inr (.inr j))
    rw [cap] at h
    simp only [model, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_neg] at h
    simp only [adjust, shift, height, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum]
    omega
  · intro p price k bound
    have best := probe cert _ (candidate price bound)
    simpa [model, dotProduct, Fintype.sum_sum_type, shift, height, sub_eq_add_neg] using best

end GroupOptimization.GeneralDeltaIP.Stable.Bid
