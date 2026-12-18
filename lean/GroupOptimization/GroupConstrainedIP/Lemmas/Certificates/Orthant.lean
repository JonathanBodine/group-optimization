import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Corner

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}
  {x : Vec ℚ n}

open LP
open GroupOptimization.Circuits (realVec realMat)

def stack (A : Mat ℤ p n) (C : Mat ℤ m n) : Mat ℤ (p+m) n := Matrix.of (Fin.append A C)

@[simp] theorem stack_left (A : Mat ℤ p n) (C : Mat ℤ m n) (i : Fin p) (j : Fin n) :
    stack A C (i.castAdd m) j = A i j := congrFun (Fin.append_left A C i) j

@[simp] theorem stack_right (A : Mat ℤ p n) (C : Mat ℤ m n) (i : Fin m) (j : Fin n) :
    stack A C (i.natAdd p) j = C i j := congrFun (Fin.append_right A C i) j

theorem join_le {C : Mat ℤ m n} {d : Vec ℤ m} :
    overQ (stack A C) *ᵥ x ≤ intVec ℚ (Fin.append b d) ↔
    overQ A *ᵥ x ≤ intVec ℚ b ∧ overQ C *ᵥ x ≤ intVec ℚ d := by
  simp only [Pi.le_def,Fin.forall_fin_add,stack_left,stack_right,overQ,Matrix.mulVec,intVec,Matrix.map_apply,
    Matrix.of_apply,Fin.append_left,Fin.append_right]

def signs (A : Mat ℤ p n) (x : Vec ℚ n) (i : Fin n) : ℤ :=
  if weight A = 0 then if x i ≤ 0 then 1 else -1 else 0

def extend (A : Mat ℤ p n) (x : Vec ℚ n) := stack A (diagonal (signs A x))

theorem diagonalQ (s : Vec ℤ n) (x : Vec ℚ n) (i : Fin n) :
    (overQ (diagonal s) *ᵥ x) i = (s i : ℚ) * x i := by
  simp [overQ,diagonal,mulVec,dotProduct]

theorem extended (h : Best A b c x) :
    Best (extend A x) (Fin.append b 0) c x := by
  refine ⟨real_feasible (A := extend A x) (join_le.mpr ⟨h.feasible,?_⟩),?_⟩
  · intro i
    rw [diagonalQ]
    by_cases a : weight A = 0 <;> by_cases z : x i ≤ 0 <;> simp [signs,a,z,intVec] <;> linarith
  intro y hy
  apply h.2 y
  intro i
  simpa [realMat,extend,Matrix.mulVec,intVec,toReal,ratVec] using hy (i.castAdd n)

theorem extended_weight (A : Mat ℤ p n) (x : Vec ℚ n) : weight (extend A x) ≠ 0 := by
  apply weight_ne
  intro d hd
  by_cases zero : weight A = 0
  · ext i
    have hi : (overQ (diagonal (signs A x)) *ᵥ d) i = 0 := by
      simpa [extend,overQ,Matrix.mulVec] using congrFun hd (i.natAdd p)
    rw [diagonalQ] at hi
    by_cases e : x i ≤ 0 <;> simpa [signs,e,zero] using hi
  have hh : overQ A *ᵥ d = 0 := by
    ext i
    simpa [extend,overQ,Matrix.mulVec] using congrFun hd (i.castAdd n)
  have nd : ((overQ A)ᵀ * overQ A).det ≠ 0 := by rw [← castWeight];exact_mod_cast zero
  exact Matrix.mulVec_injective_of_det_ne_zero nd
    (by rw [← mulVec_mulVec,hh,mulVec_zero,mulVec_zero])

theorem project {y : Vec ℚ n} (h : Vertex (extend A x) (intVec ℚ (Fin.append b 0)) y)
    (rank : (overQ A).rank = n) : Vertex A (intVec ℚ b) y := by
  have hz := fullWeight rank
  refine ⟨(join_le.mp h.1).1,fun d hd ↦ h.2 d ?_⟩
  intro i
  cases i using Fin.addCases with
  | left i => simpa [extend,overQ,mulVec,intVec] using hd i
  | right i =>
    intro _
    have z : signs A x = 0 := funext fun i ↦ by simp [signs,hz]
    simp [extend,overQ,mulVec,z]

def repair (solve : LPSolver) (A : Mat ℤ p n) (b : Vec ℤ p) (c : Vec ℤ n) (x : Vec ℚ n) (k : ℕ) :=
  let R := extend A x
  let t := Fin.append b (0 : Vec ℤ n)
  let y := (call solve (overQ R) (intVec ℚ t) (intVec ℚ (perturb R c))).x
  display R t y k

theorem repair_ok {solve : LPSolver} (ok : LPCorrect solve) (h : Best A b c x)
    {k : ℕ} (hk : 0 < k) :
    ∃ z : Fractions n, repair solve A b c x k = .fractions z ∧
      let y := (k : ℚ) • z.val
      overQ A *ᵥ y ≤ intVec ℚ b ∧ intVec ℚ c ⬝ᵥ x ≤ intVec ℚ c ⬝ᵥ y ∧
        ((overQ A).rank = n → Vertex A (intVec ℚ b) y) := by
  have pert := refineBest solve ok (extended h)
  have v := corner pert (extended_weight _ _)
  obtain ⟨z,e,g⟩ := display_ok v hk
  refine ⟨z,e,?_⟩
  dsimp only
  rw [g]
  have main : Best _ _ _ _ := maximize pert
  exact ⟨(join_le.mp v.1).1,main.ge (extended h).feasible,project v⟩

end GroupOptimization.GroupConstrainedIP.Certificates
