import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.Eqns

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

def limits (l : Vec (Option ℤ) n) : Mat ℤ n n :=
  diagonal (fun j ↦ if (l j).isSome then 1 else 0)
def ends (l : Vec (Option ℤ) n) : Vec ℤ n := fun i ↦ (l i).getD 0

def system (A : Mat ℤ p n) (l u : Vec (Option ℤ) n) :=
  stack (stack A (-A)) (stack (-(limits l)) (limits u))
def rhs (b : Vec ℤ p) {n : ℕ} (l u : Vec (Option ℤ) n) :=
  Fin.append (Fin.append b (-b)) (Fin.append (-(ends l)) (ends u))

variable {l u : Vec (Option ℤ) n} {x : Vec ℝ n}

theorem lower (l : Vec (Option ℤ) n) (x : Vec ℝ n) (i : Fin n) :
    (realMat (limits l) *ᵥ x) i = if (l i).isSome then x i else 0 := by
  simp [realMat,limits,diagonal,mulVec,dotProduct,ite_mul]

theorem stackReal {C : Mat ℤ m n} {d : Vec ℤ m} :
    region (stack A C) (Fin.append b d) x ↔ region A b x ∧ region C d x := by
  simp only [region,Pi.le_def,Fin.forall_fin_add,stack_left,stack_right,realMat,Matrix.mulVec,intVec,
    Matrix.map_apply,Fin.append_left,Fin.append_right]

theorem negative : region (-A) (-b) x ↔ intVec ℝ b ≤ realMat A *ᵥ x := by
  have e : intVec ℝ (-b) = -intVec ℝ b := by ext;simp [intVec]
  have f : realMat (-A) = -realMat A := by ext;simp [realMat]
  rw [region,e,f,neg_mulVec,neg_le_neg_iff]

theorem system_iff : region (system A l u) (rhs b l u) x ↔
    realMat A *ᵥ x = intVec ℝ b ∧ RealIntervals l u x := by
  rw [system,rhs,stackReal,stackReal,stackReal,negative,negative]
  unfold region
  rw [← le_antisymm_iff]
  apply and_congr_right
  intro _
  apply and_congr <;> apply forall_congr' <;> intro i
  · cases e : l i <;> simp [lower,e,ends,intVec]
  cases e : u i <;> simp [lower,e,ends,intVec]

def floor (v : Fractions n) : Vec ℤ n := fun j ↦ v.num j / (v.den j : ℤ)

theorem floor_eq (v : Fractions n) (j : Fin n) : floor v j = ⌊toReal v.val j⌋ := by
  simp [floor,toReal,ratVec,Fractions.val,Int.floor_div_natCast]

def left (v : Fractions n) (R : ℕ) : Vec ℤ n := fun i ↦ floor v i - R
def right (v : Fractions n) (R : ℕ) : Vec ℤ n := fun i ↦ floor v i + R

theorem rounded {v : Fractions n} {z : Vec ℤ n} {R : ℕ}
    (h : ∀ j, |(z j : ℝ) - toReal v.val j| ≤ (R : ℝ)) : left v R ≤ z ∧ z ≤ right v R := by
  constructor <;> intro i
  · obtain ⟨_,h'⟩ := abs_le.mp (h i)
    rw [left,floor_eq,sub_le_iff_le_add,← Int.cast_le (R := ℝ),Int.cast_add,Int.cast_natCast]
    exact (Int.floor_le _).trans (by linarith [(abs_le.mp (h i)).1])
  obtain ⟨_,h'⟩ := abs_le.mp (h i)
  rw [right,floor_eq,← sub_le_iff_le_add,Int.le_floor,Int.cast_sub,Int.cast_natCast]
  linarith

end GroupOptimization.GroupConstrainedIP.Intervals
