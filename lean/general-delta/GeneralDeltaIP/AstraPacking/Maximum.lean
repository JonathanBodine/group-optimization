import GeneralDeltaIP.AstraPacking.Expansion

/-! # A longer binary partition would lift to a longer conformal one -/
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

theorem nonneg {y : Fin (count f) → ℤ} (h : ∀ j, y j = 0 ∨ y j = 1) (j) :
    0 ≤ ∑ t : Rows f j, y (idx f ⟨j,t⟩) := by
  exact sum_nonneg fun t _ ↦ by have := h (idx f ⟨j,t⟩);omega

theorem nz {y : Fin (count f) → ℤ} (h : ∀ j, y j = 0 ∨ y j = 1)
    (a : y ≠ 0) (x : Fin N → ℤ) : project x f y ≠ 0 := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp a
  obtain ⟨⟨j,t⟩,rfl⟩ := (idx f).surjective v
  have k := single_le_sum (f := fun u ↦ y (idx f ⟨j,u⟩))
    (fun u _ ↦ show 0 ≤ y (idx f ⟨j,u⟩) by have := h (idx f ⟨j,u⟩);omega) (mem_univ t)
  have := (h _).resolve_left hv
  intro e
  have z := congrFun e j
  rw [map_eq,Pi.zero_apply] at z
  unfold direction at z
  split at z <;> simp only [neg_one_mul,one_mul] at z <;> omega

theorem maximal (hf : Longest (lattice T) x f) :
    Maximum (copied T (parent f) (sign x f)) (∑ i, part f i) (part f) := by
  have recov := recover hf.toParts
  have sum : project x f (∑ i, part f i) = x := by rw [map_sum]; simpa [recov] using hf.total
  refine ⟨⟨binary f,fun i ↦ ?_,fun i e ↦ hf.nz i ?_,rfl⟩,?_⟩
  · rw [kernel,recov];exact hf.mem i
  · rw [← recov i,e,map_zero]
  intro k g p
  have total : ∑ i, project x f (g i) = x := by rw [← map_sum,p.total,sum]
  apply hf.maximal (fun i ↦ project x f (g i))
  refine ⟨fun i ↦ ?_,fun i ↦ nz (p.binary i) (p.nonempty i) x,?_,total⟩
  · change T *ᵥ _ = 0
    rw [← kernel];exact p.ker i
  intro i j
  have non (t : Fin k) (h : 0 ≤ x j) : 0 ≤ project x f (g t) j := by
    rw [map_eq,direction,ite_eq_right (not_lt.mpr h),one_mul]
    exact nonneg (p.binary t) _
  have le (h : x j < 0) : project x f (g i) j ≤ 0 := by
    rw [map_eq,direction,ite_eq_left h,neg_one_mul]
    exact neg_nonpos.mpr (nonneg (p.binary i) _)
  refine ⟨non i,fun h ↦ ?_⟩
  rcases h.eq_or_lt with e|h
  · have z : ∑ t, project x f (g t) j = 0 := by simpa only [Finset.sum_apply,e] using congrFun total j
    exact (sum_eq_zero_iff_of_nonneg (fun t _ ↦ non t e.ge) |>.mp z i (mem_univ _)).le
  exact le h

end Expansion
end GroupOptimization.GeneralDeltaIP.AstraPacking