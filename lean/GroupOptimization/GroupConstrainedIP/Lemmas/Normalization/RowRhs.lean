import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowSpan

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset MinorBounds OrderedRow IP GroupSFM GroupSFM.Machine
open Circuits (columns realMat μ)
open scoped Classical
variable {p n k r D : ℕ} {T : Mat ℤ p n} {w v : Fin k → OrderedRow n} {U : Submodule ℝ (Vec ℝ n)}
open Certificates

def rhs (w : Fin k → OrderedRow n) : Fractions k :=
  ⟨fun i ↦ (w i).num,fun i ↦ (w i).den,fun i ↦ (w i).pos⟩

def baseTargets (b : Vec ℤ p) (w : Fin k → OrderedRow n) (i : Fin k) : Vec ℤ (p+i.val) :=
  Fin.append ((factor (rhs w) : ℤ) • b) (fun j : Fin i.val ↦ clearVec (rhs w) (j.castLE i.isLt.le))

def numer (b : Vec ℤ p) (h : Retained T w D) (i : Fin k) : ℤ :=
  orderedDet (frameAt T w i) (pivot h i) * clearVec (rhs w) i -
    coeff (frameAt T w i) (pivot h i) (w i).w ⬝ᵥ baseTargets b w i

def denom (h : Retained T w D) (i : Fin k) : ℤ :=
  (factor (rhs w) : ℤ) * divisor D (raw (frameAt T w i) (pivot h i) (w i).w)

theorem denom_ne (h : Retained T w D) (i : Fin k) : denom h i ≠ 0 := by
  exact mul_ne_zero (Int.natCast_ne_zero.mpr (positive _).ne')
    (Int.natCast_ne_zero.mpr (divisor_ok _ _).1.ne')

def result (b : Vec ℤ p) (h : Retained T w D) (i : Fin k) : OrderedRow n :=
  ⟨short h i,numer b h i / denom h i,1,by decide⟩

theorem condition (i : Fin k) (x : Vec ℚ n) :
    ((w i).den : ℚ) * (intVec ℚ (w i).w ⬝ᵥ x) = (w i).num ↔
    intVec ℚ (w i).w ⬝ᵥ x = (rhs w).val i := by
  have h : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).pos.ne'
  rw [Fractions.val,eq_div_iff (by exact h),mul_comm]
  rfl

variable {b : Vec ℤ p} {x : Vec ℚ n}

theorem firstRows {i : Fin k} (hx : PrefixSolution T b w i.val x) :
    intVec ℚ (baseTargets b w i) =
      (factor (rhs w) : ℚ) • ((overQ (frameAt T w i))ᵀ *ᵥ x) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    have hh := congrFun hx.1 j
    change (intVec ℚ (T j) ⬝ᵥ x) = (b j : ℚ) at hh
    simp only [intVec,baseTargets,Fin.append_left,Pi.smul_apply,frameAt,Matrix.mulVec,
      transpose_apply,overQ,Matrix.map_apply,stack_left,smul_eq_mul,Int.cast_mul,
      Int.cast_natCast,Int.coe_castRingHom]
    rw [← hh]; rfl
  | right j =>
    let l := j.castLE i.isLt.le
    have hh := (condition l x).mp (hx.2 l j.isLt)
    have hm := congrFun (cleared (rhs w)) l
    rw [Pi.smul_apply,← hh] at hm
    simp only [intVec,baseTargets,Fin.append_right,Pi.smul_apply,frameAt,Matrix.mulVec,
      transpose_apply,overQ,Matrix.map_apply,stack_right,smul_eq_mul,Int.coe_castRingHom]
    exact hm

theorem scaled_eq (h : Retained T w D) (i : Fin k) (hx : PrefixSolution T b w i.val x) :
    (denom h i : ℚ) * (intVec ℚ (short h i) ⬝ᵥ x) = (numer b h i : ℚ) ↔
      ((w i).den : ℚ) * (intVec ℚ (w i).w ⬝ᵥ x) = (w i).num := by
  let A := frameAt T w i
  let K := pivot h i
  let c := coeff A K (w i).w
  let m := factor (rhs w)
  let d := divisor D (raw A K (w i).w)
  have he : (d : ℚ) • intVec ℚ (short h i) =
      (orderedDet A K : ℚ) • intVec ℚ (w i).w - overQ A *ᵥ intVec ℚ c := by
    rw [← show intVec ℚ (A *ᵥ c) = overQ A *ᵥ intVec ℚ c from funext ((Int.castRingHom ℚ).map_mulVec A c)]
    ext j
    have eq := congrFun (scale_divided D (raw A K (w i).w)) j
    change (d : ℤ) * short h i j = orderedDet A K * (w i).w j - (A *ᵥ c) j at eq
    simp only [Pi.smul_apply,intVec,smul_eq_mul,Pi.sub_apply]
    exact_mod_cast eq
  have hn : (numer b h i : ℚ) = (orderedDet A K : ℚ) *
      (m * (rhs w).val i) - intVec ℚ c ⬝ᵥ (m • ((overQ A)ᵀ *ᵥ x)) := by
    have ht := firstRows hx
    have hr := congrFun (cleared (rhs w)) i
    rw [Pi.smul_apply, smul_eq_mul] at hr
    rw [← hr, ← Nat.cast_smul_eq_nsmul ℚ, ← ht]
    simp only [numer,Int.cast_sub,Int.cast_mul]
    exact congrArg (_ - ·) ((Int.castRingHom ℚ).map_dotProduct c (baseTargets b w i))
  have hh : (denom h i : ℚ) = m * (d : ℚ) := by simp [denom,d,m,A,K]
  have hp : (orderedDet A K : ℚ) ≠ 0 := by exact_mod_cast pivot_ne h i
  have hm : (m : ℚ) ≠ 0 := (posQ _).ne'
  rw [condition,hh,hn,mul_assoc,← smul_eq_mul (d : ℚ),← smul_dotProduct,he,sub_dotProduct,
    smul_dotProduct,smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ,dotProduct_smul,smul_eq_mul,dotProduct_mulVec,vecMul_transpose,mul_sub,sub_left_inj,
    mul_left_comm, mul_right_inj' hp, mul_right_inj' hm]

end GroupOptimization.GroupConstrainedIP.RowBound
