import GeneralDeltaIP.Triangular.Bounds
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.Saturation.Duality

/-! # Orthogonal duality of triangular lists

An optimal binary lift determines a rational space. A simultaneous basis
for its rational perpendicular gives a binary lift of the perpendicular
space. The two integer matrices are exactly orthogonal. On disjoint pairs,
the pairings transpose because the lifted words are orthogonal and the
zero-one representatives have disjoint supports. Reversing the order
recovers the same triangular conditions on the dual space.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Binary Saturation

variable {ι : Type} [Fintype ι] {r s k : ℕ}
  {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) ι ℤ}

omit [Fintype ι] in
theorem Apart.symm {x y : ι → ZMod 2} (h : Apart x y) : Apart y x :=
  fun e he => not_ne_iff.mp (fun hx => he (h e hx))

omit [Fintype ι] in
private theorem digits_cocycle (A : Matrix (Fin r) ι ℤ) (t : Fin r → ZMod 2) (e : ι) :
    ((digits t ᵥ* A) e : ZMod 2) = cocycle A t e := by
  simp [cocycle, vecMul, dotProduct]

private theorem four_dvd_cross_sum {x y : ι → ZMod 2} (hd : Apart x y)
    {u v : ι → ℤ} (hu : ∀ e, (u e : ZMod 2) = x e) (hv : ∀ e, (v e : ZMod 2) = y e)
    (ho : u ⬝ᵥ v = 0) : (4 : ℤ) ∣ u ⬝ᵥ digits y + v ⬝ᵥ digits x := by
  have he : digits x ⬝ᵥ digits y = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases hx : x e = 0
    · simp [digits, hx]
    · simp [digits, hd e hx]
  have hm : (4 : ℤ) ∣ (u - digits x) ⬝ᵥ (v - digits y) := by
    apply Finset.dvd_sum
    intro e _
    have hx : (2 : ℤ) ∣ u e - digits x e := by
      have h0 : ((u e - digits x e : ℤ) : ZMod 2) = 0 := by simp [hu]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    have hy : (2 : ℤ) ∣ v e - digits y e := by
      have h0 : ((v e - digits y e : ℤ) : ZMod 2) = 0 := by simp [hv]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    exact mul_dvd_mul hx hy
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ho, he, dotProduct_comm (digits x)] at hm
  omega

/-- Testing a cocycle parameter on the opposite lift transposes the pairing. -/
theorem pairing_dual (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A))
    {t : Fin r → ZMod 2} {u : Fin s → ZMod 2} (hd : Apart (cocycle B u) (cocycle A t)) :
    pairing A (cocycle B u) t = pairing B (cocycle A t) u := by
  have hx : cocycle B u ∈ dual (Binary.rowSpace A) := ha ▸ cocycle_mem B u
  have hy : cocycle A t ∈ dual (Binary.rowSpace B) := by
    rw [ha, dual_dual]
    exact cocycle_mem A t
  have he : (digits u ᵥ* B) ⬝ᵥ (digits t ᵥ* A) = 0 := by
    rw [dotProduct_comm, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ho,
      zero_mulVec, dotProduct_zero]
  have hm := four_dvd_cross_sum hd (digits_cocycle B u) (digits_cocycle A t) he
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, ← twice_halfCycle hy, ← twice_halfCycle hx,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hm
  rw [pairing_eq_lift A _ (cast_digits t), pairing_eq_lift B _ (cast_digits u), ← sub_eq_zero,
    ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

theorem IsList.dual_exists {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2}
    (h : IsList A x t) (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A)) :
    ∃ y : Fin k → ι → ZMod 2, ∃ u, IsList B y u := by
  have he (i : Fin k) : ∃ u, cocycle B u = x i := by
    rw [← mem_rowSpace_iff, ha]
    exact h.cycle i
  choose u hu using he
  have hd (i j : Fin k) (hij : i ≤ j) : Apart (cocycle B (u j.rev)) (cocycle A (t i.rev)) := by
    rw [hu]
    exact h.apart _ _ (Fin.rev_le_rev.mpr hij)
  refine ⟨fun i => cocycle A (t i.rev), fun j => u j.rev, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [ha, dual_dual]
    exact cocycle_mem _ _
  · exact fun i j hij => (hd i j hij).symm
  · intro i
    rw [← pairing_dual ho ha (hd i i le_rfl), hu]
    exact h.diagonal i.rev
  · intro i j hij
    rw [← pairing_dual ho ha (hd i j hij.le), hu]
    exact h.upper _ _ (Fin.rev_lt_rev.mpr hij)

theorem maxLength_dual_le (ho : A * Bᵀ = 0) (ha : Binary.rowSpace B = dual (Binary.rowSpace A)) :
    maxLength A ≤ maxLength B := by
  obtain ⟨_, _, h⟩ := exists_longest A
  obtain ⟨_, _, hb⟩ := h.dual_exists ho ha
  exact hb.le_maxLength

theorem tau_dual_le (U : Submodule (ZMod 2) (ι → ZMod 2)) : tau (dual U) ≤ tau U := by
  obtain ⟨r, A, hA, he⟩ := exists_optimal U
  obtain ⟨s, B, hp, hi, hb⟩ := exists_simultaneous_presentation (dual (Cap.rowSpace A))
  have hB : Lifts B (dual U) := by
    refine ⟨hi, ?_⟩
    rw [modTwo_dual, hA.modTwo_eq] at hb
    exact hb
  have ho : B * Aᵀ = 0 := by
    simpa using congrArg Matrix.transpose (hA.presents.orthogonal hp)
  rw [← he]
  apply hB.tau_le.trans
  exact maxLength_dual_le ho (by rw [hB.2, dual_dual, hA.2])

@[simp] theorem tau_dual (U : Submodule (ZMod 2) (ι → ZMod 2)) : tau (dual U) = tau U :=
  le_antisymm (tau_dual_le U) (by simpa using tau_dual_le (dual U))

end GroupOptimization.GeneralDeltaIP.Triangular
