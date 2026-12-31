import GeneralDeltaIP.BranchCode.Basic
import GeneralDeltaIP.Normal.Pivot

/-! # Reading equations on a branch with a common pivot

The signed adjugate gives an integer vector on the selected columns.
Its extension by zero and a scaled feasible word have the same image
under the branch matrix. Their difference therefore vanishes under
each of the comparison matrices.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Panel.PivotRead

open Matrix
open GroupOptimization.GeneralDeltaIP.Normal (cols block nonsingular)

variable {D : Gain.Panel} {k L m : ℕ} (h : D.Valid k L) (v : Fin D.j → ℤ)

def scaled : Fin (D.p + D.j) → ℤ :=
  IP.Lattice.numerator (block h.full) *ᵥ D.rhs v

def recover (R : Matrix (Fin m) (Fin D.J.n) ℤ) (i : Fin m) : ℤ :=
  ((R.submatrix id (cols h.full)) *ᵥ scaled h v) i / ((block h.full).det.natAbs : ℤ)

private theorem extend (R : Matrix (Fin m) (Fin D.J.n) ℤ) :
    R *ᵥ (∑ j, Pi.single (cols h.full j) (scaled h v j)) =
      (R.submatrix id (cols h.full)) *ᵥ scaled h v := by
  rw [mulVec_sum]
  simp_rw [mulVec_single]
  funext i
  rw [Finset.sum_apply]
  rfl

theorem recover_eq (R : Matrix (Fin m) (Fin D.J.n) ℤ)
    (hr : ∀ z, D.A *ᵥ z = 0 → R *ᵥ z = 0)
    (x : Fin D.J.n → ℤ) (hx : D.A *ᵥ x = D.rhs v) :
    recover h v R = R *ᵥ x := by
  let z : Fin D.J.n → ℤ := ∑ j, Pi.single (cols h.full j) (scaled h v j)
  let d : ℤ := (block h.full).det.natAbs
  have hd : d ≠ 0 := by
    unfold d
    exact_mod_cast Int.natAbs_ne_zero.mpr (nonsingular h.full)
  have hz : D.A *ᵥ z = d • D.rhs v := by
    rw [extend]
    change block h.full *ᵥ scaled h v = _
    rw [scaled, mulVec_mulVec, IP.Lattice.numerator, Matrix.mul_smul, mul_adjugate,
      smul_smul, Int.sign_mul_self, smul_mulVec, one_mulVec]
  have he := hr (z - d • x) (by rw [mulVec_sub, hz, mulVec_smul, hx, sub_self])
  rw [mulVec_sub, sub_eq_zero, mulVec_smul, extend] at he
  funext i
  rw [recover, he, Pi.smul_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel_left _ hd

def clip (b : ℕ) (t : Fin m → ℤ) (i : Fin m) : ℤ :=
  max (-(b : ℤ)) (min (b : ℤ) (t i))

/-- Clipping keeps even an inconsistent branch within the gain budget.
It changes no reading that can be witnessed by a binary word. -/
theorem correct (M : ℕ) (hw : ∀ a j, |D.J.W a j| ≤ (M : ℤ)) :
    D.Reads M v (recover h v D.J.T) (clip (D.J.n * M) (recover h v D.J.W)) := by
  constructor
  · intro a
    rw [clip, abs_le]
    omega
  intro x hh hp hb
  have hx : D.A *ᵥ x = D.rhs v := by rw [D.mul_A, hh, hp, rhs]
  have ht := recover_eq h v D.J.T (fun z hz ↦ ((h.same z).mp hz).1) x hx
  have hg := recover_eq h v D.J.W (fun z hz ↦ ((h.same z).mp hz).2) x hx
  refine ⟨ht.symm, ?_⟩
  let I : Box D.J.n := ⟨0, 1, fun _ ↦ ⟨le_rfl, zero_le_one, le_rfl⟩⟩
  have hi : I.Contains x := by
    intro j
    change 0 ≤ x j ∧ x j ≤ 1
    have := hb j
    omega
  funext a
  have ha := abs_le.mp (hi.gain_le hw a)
  rw [hg, clip, min_eq_right ha.2, max_eq_right ha.1]

end GroupOptimization.GeneralDeltaIP.Gain.Panel.PivotRead
