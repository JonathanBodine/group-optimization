import TrimodularIP.RepresentativeCode.SplitProgram
import TrimodularIP.RepresentativeCode.Contract

/-! # A rational LP call to compute the signed decomposition -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open GroupConstrainedIP.Certificates
namespace SignedLP

variable {A : Mat ℤ m n} {h : Vec ℤ m} {x c : Vec ℚ m}

def first (A : Mat ℤ m n) : Mat ℤ m (n+n) := (stack Aᵀ (0 : Mat ℤ n m))ᵀ

def second (A : Mat ℤ m n) : Mat ℤ m (n+n) := (stack (0 : Mat ℤ n m) Aᵀ)ᵀ

def system (A : Mat ℤ m n) := stack (first A + second A) (stack (-first A) (-second A))

def rhs (x : Vec ℚ m) := Fin.append x (0 : Vec ℚ (m+m))

def scores (h : Vec ℤ m) (c : Vec ℚ m) :=
  Fin.append ((-30 : ℚ) • c) (Fin.append (-intVec ℚ h) (intVec ℚ h))

def target (A : Mat ℤ m n) (h : Vec ℤ m) (c : Vec ℚ m) :=
  (overQ (system A))ᵀ *ᵥ scores h c

def answer (A : Mat ℤ m n) (x c : Vec ℚ m) (h : Vec ℤ m) :=
  LP.call Toolkit.engine (overQ (system A)) (rhs x) (target A h c)

theorem answer_valid (A : Mat ℤ m n) (x c : Vec ℚ m) (h : Vec ℤ m) :
    LP.Valid (overQ (system A)) (rhs x) (target A h c) (answer A x c h) :=
  LP.call_valid Toolkit.certified.1 _ _ _

def head {α : Type} (z : Vec α (n+n)) : Vec α n := fun i ↦ z (i.castAdd n)

def tail {α : Type} (z : Vec α (n+n)) : Vec α n := fun i ↦ z (i.natAdd n)

def top {α : Type} (z : Vec α (m+(m+m))) : Vec α m := fun i ↦ z (i.castAdd (m+m))

def mid {α : Type} (z : Vec α (m+(m+m))) : Vec α m := fun i ↦ z ((i.castAdd m).natAdd m)

def bot {α : Type} (z : Vec α (m+(m+m))) : Vec α m := fun i ↦ z ((i.natAdd m).natAdd m)

theorem apply_first (A : Mat ℤ m n) (z : Vec ℝ (n+n)) :
    realMat (first A) *ᵥ z = realMat A *ᵥ head z := by
  ext i
  simp only [mulVec,dotProduct,Fin.sum_univ_add,realMat,map_apply,first,transpose_apply,stack_left,
    stack_right,Matrix.zero_apply,map_zero,zero_mul,sum_const_zero,add_zero,head]

theorem apply_second (A : Mat ℤ m n) (z : Vec ℝ (n+n)) :
    realMat (second A) *ᵥ z = realMat A *ᵥ tail z := by
  ext i
  simp only [mulVec,dotProduct,Fin.sum_univ_add,realMat,map_apply,second,transpose_apply,stack_left,
    stack_right,Matrix.zero_apply,map_zero,zero_mul,sum_const_zero,zero_add,tail]

theorem apply_system (A : Mat ℤ m n) (z : Vec ℝ (n+n)) :
    realMat (system A) *ᵥ z = Fin.append
      (realMat A *ᵥ head z + realMat A *ᵥ tail z)
      (Fin.append (-(realMat A *ᵥ head z)) (-(realMat A *ᵥ tail z))) := by
  rw [← apply_first,← apply_second]
  ext i
  cases i using Fin.addCases with
  | left i =>
    simp [realMat,system,mulVec,dotProduct,stack_left,add_mul,sum_add_distrib]
  | right i =>
    cases i using Fin.addCases <;> simp only [realMat,system,mulVec,dotProduct,
      stack_left,stack_right,neg_mul,Fin.append_left,Fin.append_right,Pi.neg_apply,
      map_apply,Matrix.neg_apply,map_neg,sum_neg_distrib]

theorem objective (A : Mat ℤ m n) (h : Vec ℤ m) (c : Vec ℚ m) :
    LP.toReal (target A h c) = (realMat (system A))ᵀ *ᵥ LP.toReal (scores h c) :=
  (LP.cast_mul (system A)ᵀ _).symm

theorem no_ray {z : Vec ℚ (n+n)} (hz : overQ (system A) *ᵥ z ≤ 0) :
    target A h c ⬝ᵥ z ≤ 0 := by
  have e := LP.real_direction (A := system A) hz
  rw [apply_system] at e
  have eq : realMat (system A) *ᵥ LP.toReal z = 0 := by
    rw [apply_system]
    have hin (i : Fin m) := e (i.castAdd (m+m))
    have hy (i : Fin m) := e ((i.castAdd m).natAdd m)
    have hz' (i : Fin m) := e ((i.natAdd m).natAdd m)
    simp only [Fin.append_left,Fin.append_right,Pi.neg_apply,Pi.add_apply,Pi.zero_apply] at hin hy hz'
    ext i
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left,Pi.add_apply,Pi.zero_apply]; linarith [hin i,hy i,hz' i]
    | right i =>
      cases i using Fin.addCases with
      | left i => simp only [Fin.append_right,Fin.append_left,Pi.zero_apply,Pi.neg_apply];linarith [hin i,hy i,hz' i]
      | right i => simp only [Fin.append_right,Pi.zero_apply,Pi.neg_apply];linarith [hin i,hy i,hz' i]
  apply (Rat.cast_nonpos (K := ℝ)).mp
  rw [← LP.cast_dot,objective,mulVec_transpose,← dotProduct_mulVec,eq,dotProduct_zero]

theorem cert (A : Mat ℤ m n) (h : Vec ℤ m) (c : Vec ℚ m) (hx : 0 ≤ x) :
    let r := answer A x c h
    realMat (system A) *ᵥ LP.toReal r.x ≤ LP.toReal (rhs x) ∧
    0 ≤ LP.toReal r.y ∧
    (realMat (system A))ᵀ *ᵥ LP.toReal r.y = (realMat (system A))ᵀ *ᵥ LP.toReal (scores h c) ∧
    ∀ i, LP.toReal r.y i * (LP.toReal (rhs x) i - (realMat (system A) *ᵥ LP.toReal r.x) i) = 0 := by
  let r := answer A x c h
  rcases answer_valid A x c h with ⟨_,hn,_,hlt⟩|⟨_,ho,hy,he,hc,hb⟩|⟨_,_,hd,hlt⟩
  · have hnn : 0 ≤ rhs x := by
      intro i
      cases i using Fin.addCases with
      | left i => simpa [rhs] using hx i
      | right i => simp [rhs]
    exact (hlt.not_ge (sum_nonneg fun i _ ↦ mul_nonneg (hnn i) (hn i))).elim
  · have hp : realMat (system A) *ᵥ LP.toReal r.x ≤ LP.toReal (rhs x) := LP.real_feasible ho
    have hn : 0 ≤ LP.toReal r.y := by rw [← LP.real_zero,LP.cast_le];exact hy
    have hdual : (realMat (system A))ᵀ *ᵥ LP.toReal r.y = LP.toReal (target A h c) :=
      (LP.cast_mul (system A)ᵀ _).trans (congrArg LP.toReal he)
    refine ⟨hp,hn,hdual.trans (objective A h c),?_⟩
    have e : LP.toReal r.y ⬝ᵥ (LP.toReal (rhs x) - realMat (system A) *ᵥ LP.toReal r.x) = 0 := by
      rw [dotProduct_sub,dotProduct_mulVec,← mulVec_transpose,hdual,
        dotProduct_comm (LP.toReal r.y),LP.cast_dot,LP.cast_dot]
      unfold r
      rw [hb,hc,sub_self]
    exact fun i ↦ (sum_eq_zero_iff_of_nonneg (f := fun j ↦ LP.toReal r.y j *
      (LP.toReal (rhs x) j - (realMat (system A) *ᵥ LP.toReal r.x) j))
      (fun j _ ↦ mul_nonneg (hn j) (sub_nonneg.mpr (hp j)))).mp e i (mem_univ _)
  exact (hlt.not_ge (no_ray hd)).elim

end SignedLP
end GroupOptimization.TrimodularIP.RepresentativeCode
