import GeneralDeltaIP.Paper3.TuttePivot

/-!
# A unit pivot lowers the size of a determinant obstruction
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical


variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}

variable {n : ℕ}

def eliminate (A : Matrix (Fin n) (Fin n) ℤ) (r c : Fin n)
    (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i ∈ s then A i j - A r c * A i c * A r j else A i j

theorem det_eliminate (A : Matrix (Fin n) (Fin n) ℤ) (r c : Fin n)
    (s : Finset (Fin n)) (off : r ∉ s) : (eliminate A r c s).det = A.det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show eliminate A r c ∅ = A by ext; simp [eliminate]]
  | @insert i s fresh ih =>
    obtain ⟨ne,away⟩ := not_or.mp (mt Finset.mem_insert.mpr off)
    let H := eliminate A r c s
    have eq : eliminate A r c (insert i s) = H.updateRow i (H i + (-A r c * A i c) • H r) := by
      ext j k
      by_cases ji : j = i
      · subst j
        simp [H,eliminate,away,fresh,sub_eq_add_neg]
      simp [H,eliminate,ji]
    rw [eq,det_updateRow_add_smul_self _ (Ne.symm ne)]
    exact ih away

theorem det_pivot (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (r c : Fin (n+1))
    (unit : |A r c| = 1) :
    |((pivot A r c).submatrix r.succAbove c.succAbove).det| = |A.det| := by
  let S := Finset.univ.erase r
  let H := eliminate A r c S
  have off : r ∉ S := Finset.notMem_erase _ _
  have diag : H r c = A r c := ite_eq_right off
  have zero (i) (ne : i ≠ r) : H i c = 0 := by
    have hit : i ∈ S := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
    simp only [H,eliminate,of_apply,ite_eq_left hit]
    rcases (abs_eq (show (0 : ℤ) ≤ 1 by decide)).mp unit with u|u <;> rw [u] <;> ring
  have same : H.submatrix r.succAbove c.succAbove =
      (pivot A r c).submatrix r.succAbove c.succAbove := by
    ext i j
    have hi : r.succAbove i ∈ S := Finset.mem_erase.mpr
      ⟨Fin.succAbove_ne _ _,Finset.mem_univ _⟩
    simp [H,eliminate,hi,pivot,Fin.succAbove_ne]
  have hdet : H.det = A.det := det_eliminate A r c S off
  rw [← same,← hdet,det_succ_column _ c,Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rw [diag,abs_mul,abs_mul,unit,abs_pow,abs_neg,abs_one,one_pow,one_mul,one_mul]
  intro i _ ne
  rw [zero _ ne,mul_zero,zero_mul]

theorem choose_unit {A : Matrix I J ℤ} {e f : J}
    (h : Both A e f) (ne : e ≠ f)
    {u : Fin (n+1) → I} {v : Fin (n+1) → J} (hv : Injective v) (big : 2 < n+1)
    (bad : 1 < |(A.submatrix u v).det|) :
    ∃ i j, v j ≠ e ∧ v j ≠ f ∧ |A (u i) (v j)| = 1 := by
  have large : ¬ Set.range v ⊆ {e,f} := by
    intro sub
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_range_of_injective hv,Nat.card_fin,Set.ncard_pair ne] at le
    omega
  obtain ⟨_,⟨j,rfl⟩,off⟩ := Set.not_subset.mp large
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at off
  have some : ∃ i, A (u i) (v j) ≠ 0 := by
    by_contra! zero
    rw [det_succ_column _ j,Finset.sum_eq_zero (fun i _ ↦ by
      rw [submatrix_apply,zero,mul_zero,zero_mul]),abs_zero] at bad
    omega
  obtain ⟨i,nz⟩ := some
  have pos := abs_pos.mpr nz
  have le := h.small ne (u i) (v j)
  exact ⟨i,j,off.1,off.2,by omega⟩

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
