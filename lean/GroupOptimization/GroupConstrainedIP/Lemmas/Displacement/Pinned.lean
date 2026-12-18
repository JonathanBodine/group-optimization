import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.BoxSystem
import GroupOptimization.GroupConstrainedIP.Lemmas.BoundedTUProblem

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Displacement
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

open private integral from GroupOptimization.GroupConstrainedIP.Lemmas.KernelTransfers
open Intervals

def pins (x d : Vec ℚ n) := ∀ j, (∃ z : ℤ, x j = z) → d j = 0

theorem pinned (hA : TotallyUnimodular A) {x : Vec ℚ n} (he : overQ A *ᵥ x = intVec ℚ b)
    (hk : ∀ d, overQ A *ᵥ d = 0 → pins x d → d = 0) : ∃ u : Vec ℤ n, intVec ℚ u = x := by
  let R := {j // ∃ z : ℤ, x j = z}
  let r : Fin p ⊕ R → Fin p ⊕ Fin n := Sum.map id Subtype.val
  let B := (A.fromRows 1).submatrix r id
  have hB : TotallyUnimodular B := ((fromRows_one_isTotallyUnimodular_iff A).mpr hA).submatrix r id
  have eq (y : Vec ℚ n) (j : R) : (overQ B *ᵥ y) (.inr j) = y j.val := by
    change ((Int.castRingHom ℚ).mapMatrix (1 : Mat ℤ n n) *ᵥ y) j.val = _
    rw [map_one,one_mulVec]
  let f : Fin p ⊕ R → ℤ := Sum.elim b fun j ↦ j.property.choose
  apply integral hB f x
  · ext (i|j)
    · exact congrFun he i
    exact (eq x j).trans j.property.choose_spec
  intro d hd
  apply hk d (funext fun i ↦ congrFun hd (.inl i))
  exact fun j h ↦ (eq d ⟨j,h⟩).symm.trans (congrFun hd _)

def fixedRows (A : Mat ℤ p n) (b : Vec ℤ p) (x d : Vec ℚ n) :=
  ∀ i, (overQ A *ᵥ x) i = intVec ℚ b i → (overQ A *ᵥ d) i = 0

theorem combine {C : Mat ℤ m n} {v : Vec ℤ m} {x d : Vec ℚ n}
    (hx : fixedRows A b x d) (hy : fixedRows C v x d) :
    fixedRows (stack A C) (Fin.append b v) x d := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa [overQ,mulVec,intVec] using hx i
  | right i => simpa [overQ,mulVec,intVec] using hy i

theorem negative {x d : Vec ℚ n} (hx : fixedRows A b x d) : fixedRows (-A) (-b) x d := by
  have e : overQ (-A) = -overQ A := by ext;simp [overQ]
  intro i
  simpa only [e,neg_mulVec,Pi.neg_apply,intVec,Int.cast_neg,neg_inj,neg_eq_zero] using hx i

theorem fixedDiag {x d : Vec ℚ n} (h : pins x d)
    {u : Vec ℤ n} (hs : ∀ j, u j = 0 ∨ u j = 1 ∨ u j = -1) (b : Vec ℤ n) :
    fixedRows (diagonal u) b x d := by
  intro i
  rw [diagonalQ,diagonalQ]
  change _ = (b i : ℚ) → _
  rcases hs i with e|e|e
  · simp [e]
  · simp only [e,Int.cast_one,one_mul]
    exact fun he ↦ h i ⟨_,he⟩
  simp only [e,Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_eq_zero]
  exact fun he ↦ h i ⟨-b i,by rw [Int.cast_neg,← he,neg_neg]⟩

theorem vertexInt (hA : TotallyUnimodular A) {l u : Vec (Option ℤ) n} {x y : Vec ℚ n}
    (hv : Vertex (Certificates.extend (system A l u) y)
      (intVec ℚ (Fin.append (rhs b l u) (0 : Vec ℤ n))) x) :
    ∃ z : Vec ℤ n, intVec ℚ z = x := by
  have ht := (join_le.mp (join_le.mp (join_le.mp hv.1).1).1)
  have hneg : overQ (-A) = -overQ A := by ext;simp [overQ]
  have e : overQ A *ᵥ x = intVec ℚ b := by
    refine le_antisymm ht.1 ?_
    have f : intVec ℚ (-b) = -intVec ℚ b := by ext;simp [intVec]
    simpa only [hneg,neg_mulVec,f,neg_le_neg_iff] using ht.2
  apply pinned hA e
  intro d hd hx
  have f : fixedRows A b x d := fun i _ ↦ congrFun hd i
  have g (t) : fixedRows (limits t) (ends t) x d :=
    fixedDiag hx (fun j ↦ by split <;> simp) _
  apply hv.2 d
  exact combine (combine (combine f (negative f)) (combine (negative (g l)) (g u)))
    (fixedDiag hx (fun j ↦ by simp only [signs];split_ifs <;> simp) _)

end GroupOptimization.GroupConstrainedIP.Displacement
