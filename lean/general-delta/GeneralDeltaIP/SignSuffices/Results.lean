import GeneralDeltaChallenges.SignPairs
import GroupOptimization.TU.Basic

/-! # Extending the pairwise sign ratios to row and column signs -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open scoped Classical

private theorem apply_signs {u v : ℤ} (hu : |u| = 1) (hv : |v| = 1) :
    v = u * ((if u * v = -1 then -1 else 1 : ℤˣ) : ℤ) := by
  have a : u = 1 ∨ u = -1 := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hu
  have b : v = 1 ∨ v = -1 := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hv
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> decide

theorem pairSuffices_of (keep : Masked) (eq : PairRatio) : PairSuffices := by
  intro r n B S x y sx sy tu
  have lx : Local B S x := fun a _ b _ _ ↦ keep _ tu S a b
  refine ⟨?_,fun hy a _ b _ _ ↦ keep _ hy S a b⟩
  intro ly
  let mark (j : Fin n) := ∃ a ∈ S, x a * y a = -1 ∧ tail B S a j
  have marked (j) (hj : j ∈ S) : mark j ↔ x j * y j = -1 := by
    constructor
    · rintro ⟨a,_,neg,path⟩
      cases path with
      | refl => exact neg
      | tail _ h => exact (h.2 hj).elim
    exact fun neg ↦ ⟨j,hj,neg,.refl⟩
  have propagate (i j) (edge : touch B i j) (hi : mark i) : mark j := by
    obtain ⟨a,ha,neg,path⟩ := hi
    by_cases hj : j ∈ S
    · apply (marked j hj).mpr
      exact (eq B S x y sx sy lx ly a ha j hj i path edge).symm.trans neg
    exact ⟨a,ha,neg,Relation.ReflTransGen.tail path ⟨edge,hj⟩⟩
  let hit (i : Fin r) := ∃ j, B i j ≠ 0 ∧ mark j
  have at_entry (i j) (nz : B i j ≠ 0) : hit i ↔ mark j := by
    constructor
    · rintro ⟨k,hk,mk⟩
      exact propagate k j ⟨i,hk,nz⟩ mk
    exact fun mj ↦ ⟨j,nz,mj⟩
  let row : Fin (r+1) → ℤˣ := Fin.cons 1 (fun i ↦ if hit i then -1 else 1)
  let col := fun j ↦ if mark j then (-1 : ℤˣ) else 1
  have change : stack B y = Matrix.of fun i j ↦
      (row i : ℤ) * stack B x i j * (col j : ℤ) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      change y j = (row 0 : ℤ) * x j * (col j : ℤ)
      simp only [row,Fin.cons_zero,Units.val_one,one_mul]
      by_cases hj : j ∈ S
      · have hu : |x j| = 1 := by simpa [hj] using sx j
        have hv : |y j| = 1 := by simpa [hj] using sy j
        simpa only [col,marked j hj] using apply_signs hu hv
      have hu : x j = 0 := by simpa [hj] using sx j
      have hv : y j = 0 := by simpa [hj] using sy j
      simp [hu,hv]
    | succ i =>
      change B i j = (row i.succ : ℤ) * B i j * (col j : ℤ)
      simp only [row,Fin.cons_succ,col]
      by_cases zero : B i j = 0
      · simp [zero]
      simp only [at_entry i j zero]
      split <;> simp
  rw [change]
  exact Polyhedra.tu_signs tu row col

end GroupOptimization.GeneralDeltaIP.SignTable
