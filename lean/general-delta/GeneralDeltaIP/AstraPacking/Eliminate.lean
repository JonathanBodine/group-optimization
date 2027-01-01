import GeneralDeltaChallenges.AstraPackingWords
import GroupOptimization.TU.Basic

/-! # Projecting a TU kernel with an additive section on the ambient group -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}

def retractAt (T : Matrix (Fin h) (Fin N) ℤ) (i : Fin h) (j : Fin N) :
    (Fin N → ℤ) →+ (Fin N → ℤ) where
  toFun x := x - Pi.single j (T i j * (T *ᵥ x) i)
  map_zero' := by simp
  map_add' x y := by
    ext k
    by_cases hk : k = j <;> simp [hk, mulVec_add]
    ring

theorem clear (tu : T.IsTotallyUnimodular) (j : Fin N) :
    ∃ (U : Matrix (Fin h) (Fin N) ℤ) (f : (Fin N → ℤ) →+ (Fin N → ℤ)),
      U.IsTotallyUnimodular ∧ (∀ y k, k ≠ j → f y k = y k) ∧
      (∀ x y, T *ᵥ x = 0 → (∀ k, k ≠ j → y k = x k) → U *ᵥ y = 0) ∧
      (∀ y, U *ᵥ y = 0 → T *ᵥ f y = 0) := by
  have vec (x y : Fin N → ℤ) (hy : ∀ k, k ≠ j → y k = x k) :
      y = x + Pi.single j (y j - x j) := by
    ext k
    by_cases hk : k = j
    · simp [hk]
    · simp [hk,hy k hk]
  by_cases nz : ∃ i, T i j ≠ 0
  · obtain ⟨i,hi⟩ := nz
    have u : T i j = 1 ∨ T i j = -1 := by
      have := abs_le.mp <| (Polyhedra.sign_iff_abs_le _).mp (tu.apply i j)
      omega
    let A : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ ↦ T i j
    let B : Matrix (Fin 1) (Fin N) ℤ := fun _ k ↦ T i k
    let C : Matrix (Fin h) (Fin 1) ℤ := fun k _ ↦ T k j
    have whole : (fromBlocks A B C T).IsTotallyUnimodular := by
      have hE : fromBlocks A B C T =
          T.submatrix (Sum.elim (fun _ ↦ i) id) (Sum.elim (fun _ ↦ j) id) := by
        ext (a|a) (b|b) <;> rfl
      exact hE.symm ▸ tu.submatrix _ _
    have inv : A⁻¹ = A := by
      apply inv_eq_left_inv
      ext k m
      rw [Matrix.mul_apply, Matrix.one_apply]
      rcases u with hu|hu <;> simp [A,hu,Subsingleton.elim k m]
    have unit : IsUnit A.det := by rw [det_fin_one, Int.isUnit_iff]; exact u
    have small := Polyhedra.tu_schur A B C T whole unit
    rw [inv] at small
    let U := T - C * A * B
    have eq (y) : U *ᵥ y = T *ᵥ retractAt T i j y := by
      change (T - C * A * B) *ᵥ y = T *ᵥ (y - Pi.single j (T i j * (T *ᵥ y) i))
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_single]
      congr 1
      ext k
      simp [mulVec,dotProduct,C,A,B,Matrix.col]
    refine ⟨U, retractAt T i j, small, ?_, ?_, fun y hy ↦ (eq y).symm.trans hy⟩
    · intro y k hk
      simp [retractAt,hk]
    · intro x y hx hy
      have v : T *ᵥ y = (y j - x j) • T.col j := by
        conv_lhs => rw [vec x y hy, mulVec_add, hx, zero_add, mulVec_single]
        ext k
        change T k j * (y j - x j) = _
        exact mul_comm _ _
      have w : T i j * (T *ᵥ y) i = y j - x j := by
        rw [v, Pi.smul_apply, smul_eq_mul]
        change T i j * (_ * T i j) = _
        rcases u with hu|hu <;> rw [hu] <;> ring
      have hit : retractAt T i j y = x := by
        change y - Pi.single j _ = x
        rw [w, sub_eq_iff_eq_add, ← vec x y hy]
      rw [eq, hit, hx]
  push Not at nz
  refine ⟨T, AddMonoidHom.id _, tu, fun _ _ _ ↦ rfl, ?_, fun _ hy ↦ hy⟩
  intro x y hx hy
  have z : T.col j = 0 := funext nz
  conv_lhs => rw [vec x y hy, mulVec_add, hx, mulVec_single,z,smul_zero,add_zero]

theorem eliminate (tu : T.IsTotallyUnimodular) (R : Finset (Fin N)) :
    ∃ (U : Matrix (Fin h) (Fin N) ℤ) (f : (Fin N → ℤ) →+ (Fin N → ℤ)),
      U.IsTotallyUnimodular ∧ (∀ y k, k ∉ R → f y k = y k) ∧
      (∀ x y, T *ᵥ x = 0 → (∀ k, k ∉ R → y k = x k) → U *ᵥ y = 0) ∧
      (∀ y, U *ᵥ y = 0 → T *ᵥ f y = 0) := by
  induction R using Finset.induction_on with
  | empty =>
    exact ⟨T,AddMonoidHom.id _,tu,fun _ _ _ ↦ rfl,
      fun x y hx hy ↦ by rw [show y = x from funext fun k ↦ hy k (notMem_empty _), hx],
      fun y hy ↦ hy⟩
  | @insert j R _ ih =>
    obtain ⟨V,f,hv,fix,down,up⟩ := ih
    obtain ⟨U,g,hu,fix',down',up'⟩ := clear hv j
    refine ⟨U, f.comp g, hu, fun y k hk ↦ ?_,?_, fun y h ↦ up _ (up' y h)⟩
    · simp only [mem_insert,not_or] at hk
      rw [AddMonoidHom.comp_apply, fix _ _ hk.2, fix' _ _ hk.1]
    intro x y hx hy
    let z := Function.update y j (x j)
    apply down' z y
    · apply down x _ hx
      intro k hk
      by_cases eq : k = j
      · simp [z,eq]
      · exact (Function.update_of_ne eq _ _).trans (hy k (by simp [eq,hk]))
    · intro k hk
      exact (Function.update_of_ne hk _ _).symm

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
