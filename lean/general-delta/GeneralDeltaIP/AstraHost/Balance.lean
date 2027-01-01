import GeneralDeltaIP.AstraHost.Deploy

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Recovering the sum-zero terminal word -/

variable {n d m v : ℕ}

theorem total_vec {A : Mat ℤ d n} {c : ℤ} (h : ∀ j, ∑ i, A.col j i = c) (x : Fin n → ℚ) :
    ∑ i, (overQ A *ᵥ x) i = (c : ℚ) * ∑ i, x i := by
  have e (j) : ∑ i, overQ A i j = (c : ℚ) := by
    change ∑ i, (A.col j i : ℚ) = _
    exact_mod_cast h j
  simp only [mulVec,dotProduct]
  rw [Finset.sum_comm,Finset.mul_sum]
  simp [← Finset.sum_mul,e]

theorem Network.Valid.balanced {B : Board m} {N : Network B} (h : N.Valid)
    (x : Fin B.d → ℚ) : ∑ i, (overQ N.U *ᵥ x) i = 0 := by
  obtain ⟨I,u⟩ := B.units
  have a (j) : N.U.col j = N.U *ᵥ B.H.col (I j) := by
    have e : N.U * B.H.submatrix id I = N.U := by rw [u,Matrix.mul_one]
    rw [← show (N.U * B.H.submatrix id I).col j = N.U *ᵥ B.H.col (I j) from
      col_mul_eq_mulVec_col ..,e]
  have s (j) : ∑ i, N.U.col j i = 0 := by
    rw [a,h.arcs]
    simp [Finset.sum_sub_distrib]
  rw [total_vec s]
  simp

theorem place_sum (p : Fin m → Fin d) (x : Fin m → ℚ) :
    ∑ i, (overQ (place p) *ᵥ x) i = ∑ j, x j := by
  have s (j) : ∑ i, (place p).col j i = 1 := by rw [place_col]; simp
  rw [total_vec s]
  simp

theorem outside_zero (p : Fin m → Fin d) (x : Fin d → ℚ) :
    overQ (outside p) *ᵥ x = 0 ↔ x = overQ (place p) *ᵥ overQ (place p)ᵀ *ᵥ x := by
  have e : overQ (outside p) = 1 - overQ (place p * (place p)ᵀ) := by
    ext i j
    simp [outside,overQ,Matrix.one_apply]
  rw [e,mapZ,sub_mulVec,one_mulVec,sub_eq_zero,mulVec_mulVec]

theorem place_left {p : Fin m → Fin d} (inj : Function.Injective p)
    (x : Fin m → ℚ) : overQ (place p)ᵀ *ᵥ overQ (place p) *ᵥ x = x := by
  rw [mulVec_mulVec,← mapZ,(place_signed inj).left]
  simp [overQ]

end GroupOptimization.GeneralDeltaIP.Astra.Host
