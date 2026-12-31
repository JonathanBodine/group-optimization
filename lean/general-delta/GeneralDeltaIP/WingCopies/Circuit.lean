import GeneralDeltaIP.WingCopies.Merge
import GeneralDeltaIP.ExportPin.Pad

/-! # Circuits with nonzero export survive merging

If two active copies carry the same label, moving one entry onto
the other preserves both readings while strictly reducing support.
A nonzero export precludes that case. The remaining active labels
are distinct, so smaller real kernel directions lift back and the
primitive divisor is unchanged.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.WingCopies

open Finset Matrix Circuits
open scoped Classical

variable {N n h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {π : Fin n → Fin N} {z : Fin n → ℤ}

theorem active_injective (circ : Circuit (null (M.submatrix id π)) z)
    (ne : P.submatrix id π *ᵥ z ≠ 0) : Set.InjOn π (Function.support z) := by
  intro i hi j hj eq
  by_contra diff
  let w := z - Pi.single i (z i) + Pi.single j (z i)
  have same {k} (A : Matrix (Fin k) (Fin N) ℤ) :
      A.submatrix id π *ᵥ w = A.submatrix id π *ᵥ z := by
    have col : (A.submatrix id π).col i = (A.submatrix id π).col j := congrArg A.col eq
    unfold w
    rw [mulVec_add, mulVec_sub, mulVec_single, mulVec_single, col, sub_add_cancel]
  have nz : w ≠ 0 := fun zero ↦ ne (by rw [← same P, zero, mulVec_zero])
  have inKer := (same M).trans (mem_null.mp circ.elementary.mem)
  have sub : Function.support (realVec w) ⊆ Function.support (realVec z) := by
    rw [support_realVec, support_realVec]
    intro k hk
    by_contra absent
    have ki : k ≠ i := fun e ↦ absent (e.symm ▸ hi)
    have kj : k ≠ j := fun e ↦ absent (e.symm ▸ hj)
    have zero : z k = 0 := by_contra absent
    exact hk (by simp [w, Pi.single_eq_of_ne ki, Pi.single_eq_of_ne kj, zero])
  have supp := circ.elementary.minimal _ (mem_null.mpr inKer) (realVec_eq_zero.not.mpr nz) sub
  rw [support_realVec, support_realVec] at supp
  have active : w i ≠ 0 := supp.symm.subset hi
  exact active (by simp [w, Pi.single_eq_of_ne diff])

private theorem restore (inj : Set.InjOn π (Function.support z))
    {y : Fin N → ℝ} (sub : Function.support y ⊆ Function.support (merge π z)) :
    merge π (fun i ↦ if z i = 0 then 0 else y (π i)) = y := by
  funext j
  by_cases hj : y j = 0
  · rw [hj]
    apply sum_eq_zero
    intro i _
    by_cases eq : π i = j <;> simp [eq, hj]
  obtain ⟨i, rfl, hi⟩ := source (sub hj)
  unfold merge
  rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left rfl]
  · exact ite_eq_right hi
  intro k _ ne
  by_cases hk : z k = 0
  · simp [hk]
  exact ite_eq_right (fun eq ↦ ne (inj hk hi eq))

theorem circuit (circ : Circuit (null (M.submatrix id π)) z)
    (ne : P.submatrix id π *ᵥ z ≠ 0) : Circuit (null M) (merge π z) := by
  have inj := active_injective circ ne
  have ker := mem_null.mp circ.elementary.mem
  rw [reading] at ker ne
  refine ⟨⟨realVec_eq_zero.not.mpr (fun hz ↦ ne (by rw [hz, mulVec_zero])),
    mem_null.mpr ker, ?_⟩, ?_⟩
  · intro y hy ny sub
    rw [support_realVec] at sub ⊢
    let w (i) := if z i = 0 then 0 else y (π i)
    have eq : merge π w = y := restore inj sub
    have nw : w ≠ 0 := by
      intro zero
      apply ny
      rw [← eq, zero]
      ext
      simp [merge]
    have valid : w ∈ null (M.submatrix id π) := by
      change (M.map (Int.castRingHom ℝ)).submatrix id π *ᵥ w = 0
      rw [reading, eq]
      exact hy
    have incl : Function.support w ⊆ Function.support (realVec z) := by
      rw [support_realVec]
      exact fun i hi hz ↦ hi (by simp [w, hz])
    have same := circ.elementary.minimal _ valid nw incl
    rw [support_realVec] at same
    refine Set.Subset.antisymm sub ?_
    intro j hj
    obtain ⟨i, rfl, hi⟩ := source hj
    have hn : w i ≠ 0 := same.symm.subset hi
    simpa [w, hi] using hn
  apply Nat.eq_one_of_dvd_one
  rw [← circ.primitive]
  apply Finset.dvd_gcd
  intro i _
  by_cases hi : z i = 0
  · simp [hi]
  have d := gcd_dvd (s := univ) (f := fun j ↦ (merge π z j).natAbs) (mem_univ (π i))
  rwa [at_copy inj hi] at d

end GroupOptimization.GeneralDeltaIP.Flow.WingCopies
