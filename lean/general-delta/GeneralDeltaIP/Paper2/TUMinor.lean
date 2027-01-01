import GeneralDeltaChallenges.Paper2TUMinor
import GroupOptimization.TU.Basic

/-! # Extracting a violating square by row and column deletion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Minor

open Matrix Polyhedra GroupSFM.Machine
open scoped Classical

variable {r s : ℕ} {A : Mat ℤ r s} {R S : Finset (Fin r)} {C : Finset (Fin s)}

theorem bad_iff (A : Mat ℤ r s) :
    ¬ A.IsTotallyUnimodular ↔ ∃ R C, Violation A R C := by
  constructor
  · intro h
    unfold IsTotallyUnimodular at h
    push Not at h
    obtain ⟨k,i,j,hi,hj,bad⟩ := h
    exact ⟨_,_,k,i,j,hi,hj,rfl,rfl,
      lt_of_not_ge fun le ↦ bad ((sign_iff_abs_le _).mpr le)⟩
  · rintro ⟨_,_,k,i,j,hi,hj,_,_,bad⟩ h
    exact bad.not_ge ((sign_iff_abs_le _).mp (h k i j hi hj))

theorem Violation.transpose (h : Violation Aᵀ C R) : Violation A R C := by
  obtain ⟨k,i,j,hi,hj,rfl,rfl,bad⟩ := h
  rw [← transpose_submatrix,det_transpose] at bad
  exact ⟨k,j,i,hj,hi,rfl,rfl,bad⟩

/-- A deleted row is represented by zero, retaining the original indexing. -/
def rows (A : Mat ℤ r s) (S : Finset (Fin r)) : Mat ℤ r s :=
  Matrix.of fun i j ↦ if i ∈ S then A i j else 0

private theorem restrict {k : ℕ} (i : Fin k → Fin r) (j : Fin k → Fin s)
    (sub : Finset.univ.image i ⊆ S) :
    (rows A S).submatrix i j = A.submatrix i j := by
  ext a b
  have mem := sub (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  simp [rows,mem]

theorem rows_iff : Violation (rows A S) R C ↔ Violation A R C ∧ R ⊆ S := by
  constructor
  · rintro ⟨k,i,j,hi,hj,rfl,rfl,bad⟩
    have sub : Finset.univ.image i ⊆ S := by
      intro v hv
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
      by_contra off
      have zero : ((rows A S).submatrix i j).det = 0 :=
        det_eq_zero_of_row_eq_zero a (fun _ ↦ by simp [rows,off])
      simp [zero] at bad
    rw [restrict i j sub] at bad
    exact ⟨⟨k,i,j,hi,hj,rfl,rfl,bad⟩,sub⟩
  · rintro ⟨⟨k,i,j,hi,hj,rfl,rfl,bad⟩,sub⟩
    exact ⟨k,i,j,hi,hj,rfl,rfl,by rwa [restrict i j sub]⟩

def scan (A : Mat ℤ r s) : ℕ → Finset (Fin r)
  | 0 => Finset.univ
  | k+1 =>
    let S := scan A k
    if h : k < r then
      if (rows A (S.erase ⟨k,h⟩)).IsTotallyUnimodular then S else S.erase ⟨k,h⟩
    else S

theorem scan_bad (bad : ¬ A.IsTotallyUnimodular) (k : ℕ) :
    ¬ (rows A (scan A k)).IsTotallyUnimodular := by
  induction k with
  | zero =>
    have e : rows A (scan A 0) = A := by ext; simp [rows,scan]
    rwa [e]
  | succ k ih =>
    rw [scan]
    split_ifs <;> assumption

private theorem essential (bad : Violation A R C) (k : ℕ) (sub : R ⊆ scan A k) :
    ∀ a ∈ scan A k, a.val < k → a ∈ R := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev : scan A (k+1) ⊆ scan A k := by
      rw [scan]
      split_ifs <;> first | exact Finset.Subset.refl _ | exact Finset.erase_subset ..
    intro a ha lt
    by_cases early : a.val < k
    · exact ih (sub.trans prev) a (prev ha) early
    have e : a.val = k := by omega
    subst k
    rw [scan] at ha
    simp only [dite_eq_left a.isLt,Fin.eta] at ha
    by_contra out
    have small : R ⊆ (scan A a.val).erase a :=
      fun i hi ↦ Finset.mem_erase.mpr ⟨by rintro rfl; exact out hi,prev (sub hi)⟩
    have stay := (bad_iff _).mpr ⟨R,C,rows_iff.mpr ⟨bad,small⟩⟩
    simp [stay] at ha

theorem recover (h : Violation (rows A (scan A r)) R C) :
    Violation A R C ∧ R = scan A r := by
  obtain ⟨bad,sub⟩ := rows_iff.mp h
  exact ⟨bad,Finset.Subset.antisymm sub fun i hi ↦ essential bad r sub i hi i.isLt⟩

def keep (A : Mat ℤ r s) := scan A r
def other (A : Mat ℤ r s) := (rows A (keep A))ᵀ
def answer (A : Mat ℤ r s) : Value :=
  .pair (.bit (decide A.IsTotallyUnimodular)) (.pair (.mask (keep A)) (.mask (keep (other A))))

theorem certificate (A : Mat ℤ r s) : verdict A (answer A) := by
  refine ⟨_,_,_,rfl,by simp,?_⟩
  intro neg
  have bad := scan_bad (of_decide_eq_false neg) r
  have tr : ¬ (other A).IsTotallyUnimodular := fun e ↦
    bad ((transpose_isTotallyUnimodular_iff _).mp e)
  obtain ⟨C,R,w⟩ := (bad_iff _).mp (scan_bad tr s)
  obtain ⟨w',rfl⟩ := recover w
  obtain ⟨w'',rfl⟩ := recover (Violation.transpose w')
  exact w''

end GroupOptimization.GeneralDeltaIP.Paper.S2.Minor
