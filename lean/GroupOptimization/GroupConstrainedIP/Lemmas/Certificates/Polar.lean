import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Orthant
noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}
  {x : Vec ℚ n}

open LP
open GroupOptimization.Circuits (realVec realMat)

def dual (A : Mat ℤ p n) := stack (-(1 : Mat ℤ p p)) (stack Aᵀ (-Aᵀ))
def target (p : ℕ) (c : Vec ℤ n) := Fin.append (0 : Vec ℤ p) (Fin.append c (-c))

theorem dual_iff {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Mat ℤ p n) (c : Vec ℤ n) (v : Vec K p) :
    (dual A).map (Int.castRingHom K) *ᵥ v ≤ intVec K (target p c) ↔
      0 ≤ v ∧ (A.map (Int.castRingHom K))ᵀ *ᵥ v = intVec K c := by
  rw [le_antisymm_iff (a := (A.map (Int.castRingHom K))ᵀ *ᵥ v)]
  simp only [Pi.le_def,Fin.forall_fin_add,dual,target,overQ,Matrix.mulVec,intVec,
    Matrix.map_apply,Fin.append_left,Fin.append_right,stack_left,stack_right,neg_apply,
    transpose_apply,Pi.neg_apply,Pi.zero_apply,Int.coe_castRingHom,Int.cast_neg,Int.cast_zero]
  simp [dotProduct,Matrix.one_apply,ite_mul]

theorem dualQ (y : Vec ℚ p) :
    overQ (dual A) *ᵥ y ≤ intVec ℚ (target p c) ↔
      0 ≤ y ∧ (overQ A)ᵀ *ᵥ y = intVec ℚ c :=
  dual_iff A c y

@[simp] theorem target_zero : target p (0 : Vec ℤ n) = 0 := by
  ext i
  cases i using Fin.addCases with
  | left i => simp [target]
  | right i => cases i using Fin.addCases <;> simp only [target,Fin.append_left,Fin.append_right,Pi.zero_apply,neg_zero]

@[simp] theorem vec_zero : intVec ℚ (0 : Vec ℤ n) = 0 := by ext;simp [intVec]
@[simp] theorem vec_neg (v : Vec ℤ n) : intVec ℚ (-v) = -intVec ℚ v := by ext;simp [intVec]

theorem dualZero {y : Vec ℚ p} :
    overQ (dual A) *ᵥ y ≤ 0 ↔ 0 ≤ y ∧ (overQ A)ᵀ *ᵥ y = 0 := by
  simpa using dualQ (A := A) (c := 0) y

theorem weak {y : Vec ℚ p} (hx : overQ A *ᵥ x ≤ intVec ℚ b)
    (hy : overQ (dual A) *ᵥ y ≤ intVec ℚ (target p c)) :
    intVec ℚ c ⬝ᵥ x ≤ intVec ℚ b ⬝ᵥ y := by
  obtain ⟨hy,he⟩ := (dualQ y).mp hy
  rw [← he, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm (intVec ℚ b)]
  exact dotProduct_le_dotProduct_of_nonneg_left hx hy

theorem optima {y : Vec ℚ p} (hx : overQ A *ᵥ x ≤ intVec ℚ b)
    (hy : overQ (dual A) *ᵥ y ≤ intVec ℚ (target p c))
    (cost : intVec ℚ c ⬝ᵥ x = intVec ℚ b ⬝ᵥ y) :
    Best A b c x ∧ Best (dual A) (target p c) (-b) y := by
  obtain ⟨hp,he⟩ := (dualQ y).mp hy
  refine ⟨⟨real_feasible (A := A) hx,fun z hz ↦ ?_⟩,
    ⟨real_feasible (A := dual A) hy,fun z hz ↦ ?_⟩⟩
  · rw [← cast_int]
    exact optimal (A := A) hp he cost rfl hz
  change realMat (dual A) *ᵥ z ≤ toReal (intVec ℚ (target p c)) at hz
  rw [cast_int] at hz
  obtain ⟨hz0,hze⟩ := (dual_iff A c z).mp hz
  have le : realVec c ⬝ᵥ toReal x ≤ realVec b ⬝ᵥ z := by
    change (realMat A)ᵀ *ᵥ z = realVec c at hze
    rw [← hze,mulVec_transpose,← dotProduct_mulVec,dotProduct_comm (realVec b)]
    apply dotProduct_le_dotProduct_of_nonneg_left _ hz0
    rw [cast_mul,← cast_int,cast_le]
    exact hx
  have val : realVec c ⬝ᵥ toReal x = realVec b ⬝ᵥ toReal y := by
    rw [← cast_int,← cast_int,cast_dot,cast_dot,cost]
  have neg : realVec (-b) = -realVec b := by ext;simp
  rw [neg,neg_dotProduct,neg_dotProduct,neg_le_neg_iff,← val]
  exact le

def extra (A : Mat ℤ p n) (v : Vec ℤ n) := stack A (Matrix.of fun _ : Fin 1 ↦ v)

def bound (p : ℕ) := Fin.append (0 : Vec ℤ p) (fun _ : Fin 1 ↦ (-1 : ℤ))

theorem extra_iff {v : Vec ℤ n} :
    overQ (extra A v) *ᵥ x ≤ intVec ℚ (bound p) ↔
    overQ A *ᵥ x ≤ 0 ∧ intVec ℚ v ⬝ᵥ x ≤ -1 := by
  rw [extra,bound,join_le,vec_zero]
  simp [Pi.le_def,overQ,mulVec,intVec]
  intro; rfl

def scaleDown (v : Vec ℤ n) (x : Vec ℚ n) : Vec ℚ n :=
  let a := -(intVec ℚ v ⬝ᵥ x)
  if a = 0 then x else a⁻¹ • x

def separate (solve : LPSolver) (A : Mat ℤ p n) (v : Vec ℤ n) (x : Vec ℚ n) :=
  repair solve (extra A v) (bound p) 0 (scaleDown v x) 1

theorem separate_ok {solve : LPSolver} (ok : LPCorrect solve)
    (hx : overQ A *ᵥ x ≤ 0) (h : intVec ℚ c ⬝ᵥ x < 0) :
    ∃ z : Fractions n, separate solve A c x = .fractions z ∧
      overQ A *ᵥ z.val ≤ 0 ∧ intVec ℚ c ⬝ᵥ z.val < 0 := by
  have f : overQ (extra A c) *ᵥ scaleDown c x ≤ intVec ℚ (bound p) := by
    rw [extra_iff,scaleDown]
    have a := neg_pos.mpr h
    simp only [a.ne',ite_false,mulVec_smul,dotProduct_smul,smul_eq_mul]
    refine ⟨fun i ↦ mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr a).le (hx i),?_⟩
    rw [inv_mul_le_iff₀ a]
    linarith
  obtain ⟨z,e,k,_⟩ := repair_ok ok (best_zero f) (Nat.zero_lt_one)
  rw [Nat.cast_one,one_smul,extra_iff] at k
  exact ⟨z,e,k.1,k.2.trans_lt (by norm_num)⟩

end GroupOptimization.GroupConstrainedIP.Certificates
