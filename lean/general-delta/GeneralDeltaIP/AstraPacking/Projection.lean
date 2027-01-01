import GeneralDeltaIP.AstraPacking.Expansion

/-! # Project the signed subword to the original integer box -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Expansion
open Gain.SignedCopies

variable {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

variable {s : Fin m → ℤ} {y : Fin (count f) → ℤ}

theorem project_box (hf : Parts (lattice T) x f)
    (hy : Conformal (SignedUnion (part f) s) y) (j : Fin N) :
    (∑ i, min 0 (s i * f i j)) ≤ project x f y j ∧
    project x f y j ≤ ∑ i, max 0 (s i * f i j) := by
  have empty : y (idx f ⟨j,none⟩) = 0 := by
    have := hy (idx f ⟨j,none⟩)
    simp [SignedUnion] at this
    omega
  rw [map_eq,Fintype.sum_option,empty,zero_add,Fintype.sum_sigma,Finset.mul_sum]
  suffices a : ∀ i : Fin m, min 0 (s i * f i j) ≤ direction (x j) *
      (∑ k, y (idx f ⟨j,some ⟨i,k⟩⟩)) ∧
      direction (x j) * (∑ k, y (idx f ⟨j,some ⟨i,k⟩⟩)) ≤ max 0 (s i * f i j) from
    ⟨sum_le_sum (fun i _ ↦ (a i).1),sum_le_sum (fun i _ ↦ (a i).2)⟩
  intro i
  have cut (k : Fin (f i j).natAbs) :
      min 0 (s i) ≤ y (idx f ⟨j,some ⟨i,k⟩⟩) ∧ y (idx f ⟨j,some ⟨i,k⟩⟩) ≤ max 0 (s i) := by
    simpa [SignedUnion,mul_ite] using hy (idx f ⟨j,some ⟨i,k⟩⟩)
  have u := sum_le_sum (s := univ) (fun k _ ↦ (cut k).1)
  have v := sum_le_sum (s := univ) (fun k _ ↦ (cut k).2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_min_of_nonneg _ _ (Int.natCast_nonneg _),
    mul_max_of_nonneg _ _ (Int.natCast_nonneg _),mul_zero] at u v
  have e : s i * f i j = direction (x j) * ((f i j).natAbs * s i : ℤ) := by
    rw [← mul_assoc,abs_part (hf.signs i),mul_comm]
  rw [e]
  unfold direction
  split <;> simp only [neg_one_mul,one_mul] <;> omega

theorem signed_box (hf : Parts (lattice T) x f) (A : Finset (Fin m))
    (hy : Conformal (SignedUnion (part f) (fun i ↦ if i ∈ A then s i else 0)) y) :
    SignedBox f A s (project x f y) := by
  intro j
  simpa [ite_mul,apply_ite] using project_box hf hy j

end Expansion
end GroupOptimization.GeneralDeltaIP.AstraPacking