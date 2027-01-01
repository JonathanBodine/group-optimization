import GeneralDeltaIP.Paper3.SubwallOrientation
import GeneralDeltaIP.StarSpan.InRows
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Linear tests for an orientation of a physical candidate

A generates the requested gradients, and B gives equations for the
actual projection. The candidate need not pass the orientation test.
Each partial orientation is tested by a single row-space membership.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r h n : ℕ}

def rows (A : Matrix (Fin r) (Fin n) ℚ) := Submodule.span ℚ (Set.range A.row)
def null (B : Matrix (Fin h) (Fin n) ℚ) := LinearMap.ker B.mulVecLin

def pairs (A : Matrix (Fin r) (Fin n) ℚ) (B : Matrix (Fin h) (Fin n) ℚ) :
    Matrix (Fin (r*h)) (Fin n) ℚ :=
  Matrix.of fun p j ↦ A (finProdFinEquiv.symm p).1 j * B (finProdFinEquiv.symm p).2 j

theorem pair_test (A : Matrix (Fin r) (Fin n) ℚ) (B : Matrix (Fin h) (Fin n) ℚ)
    (x : Fin n → ℚ) : pairs A B *ᵥ x = 0 ↔ Sends (rows A) (null B) x := by
  have eq (i : Fin r) (k : Fin h) :
      (pairs A B *ᵥ x) (finProdFinEquiv (i,k)) = (B *ᵥ (x * A.row i)) k := by
    simp only [pairs,mulVec,dotProduct,of_apply,Equiv.symm_apply_apply,Pi.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    change A i j * B k j * x j = B k j * (x j * A i j)
    ring
  constructor
  · intro u y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      change B *ᵥ (x * A.row i) = 0
      exact funext fun k ↦ by rw [← eq,u]; rfl
    | zero => simp
    | add y z _ _ f g => rw [mul_add]; exact (null B).add_mem f g
    | smul a y _ f => rw [mul_smul_comm]; exact (null B).smul_mem a f
  intro u
  ext p
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective p
  have z : B *ᵥ (x * A.row i) = 0 := u _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [eq,z]
  rfl

def system (C : Matrix (Fin h) (Fin n) ℚ) (m : ℕ) : Matrix (Fin (h+n)) (Fin n) ℚ :=
  Matrix.of (Fin.append C.row (fun i : Fin n ↦ if i.val ≤ m then (1 : Matrix (Fin n) (Fin n) ℚ).row i else 0))

def rhs (h : ℕ) (s : Fin n → Bool) (m : ℕ) : Fin (h+n) → ℚ :=
  Fin.append (fun _ : Fin h ↦ 0) (fun i : Fin n ↦ if i.val ≤ m then scalar s i else 0)

def pins (n m : ℕ) := Finset.univ.filter (fun i : Fin n ↦ i.val ≤ m)

theorem system_test (C : Matrix (Fin h) (Fin n) ℚ) (s : Fin n → Bool) (m : ℕ)
    (x : Fin n → ℚ) :
    system C m *ᵥ x = rhs h s m ↔ C *ᵥ x = 0 ∧ ∀ i ∈ pins n m, x i = scalar s i := by
  have a (i : Fin h) : (system C m *ᵥ x) (i.castAdd n) = (C *ᵥ x) i := by
    change (Fin.append C.row (fun j : Fin n ↦ if j.val ≤ m then (1 : Matrix (Fin n) (Fin n) ℚ).row j else 0) (i.castAdd n)) ⬝ᵥ x = _
    rw [Fin.append_left]
    rfl
  have b (i : Fin n) : (system C m *ᵥ x) (i.natAdd h) = if i.val ≤ m then x i else 0 := by
    change (Fin.append C.row (fun j : Fin n ↦ if j.val ≤ m then (1 : Matrix (Fin n) (Fin n) ℚ).row j else 0) (i.natAdd h)) ⬝ᵥ x = _
    rw [Fin.append_right]
    split
    · exact congrFun (one_mulVec x) i
    exact zero_dotProduct x
  constructor
  · intro eq
    refine ⟨funext fun i ↦ by rw [← a,eq,rhs,Fin.append_left]; rfl,?_⟩
    intro i hi
    have e := b i
    rw [eq,rhs,Fin.append_right,ite_eq_left (Finset.mem_filter.mp hi).2,
      ite_eq_left (Finset.mem_filter.mp hi).2] at e
    exact e.symm
  rintro ⟨z,t⟩
  funext i
  cases i using Fin.addCases with
  | left j => rw [a,z,rhs,Fin.append_left]; rfl
  | right j =>
    rw [b,rhs,Fin.append_right]
    split
    · exact t j (by simp [pins, *])
    rfl

theorem linear_trial (A : Matrix (Fin r) (Fin n) ℚ) (B : Matrix (Fin h) (Fin n) ℚ)
    (s : Fin n → Bool) (m : ℕ) :
    rhs (r*h) s m ∈ rows (system (pairs A B) m)ᵀ ↔
      trial (rows A) (null B) s (pins n m) := by
  rw [rows,row_transpose,← range_mulVecLin]
  change (∃ x, system (pairs A B) m *ᵥ x = rhs (r*h) s m) ↔ _
  simp only [system_test,pair_test,trial]

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
