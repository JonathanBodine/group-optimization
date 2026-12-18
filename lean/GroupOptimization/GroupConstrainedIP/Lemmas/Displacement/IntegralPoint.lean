import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.Pinned
import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.FiniteRun

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Displacement
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

open Intervals
@[simp] theorem product_one (b : Vec ℤ p) : Certificates.factor (whole b) = 1 := by simp [Certificates.factor,whole]
@[simp] theorem cleared_one (b : Vec ℤ p) : clearVec (whole b) = b := by ext;simp [clearVec,whole]

def point (n : ℕ) (x : Value) : Vec ℤ n := Intervals.floor (decode n x)

variable {l u : Vec (Option ℤ) n}

theorem repairIntegral {x : Vec ℚ n} {c : Vec ℤ n} (ok : LPCorrect s)
    (ht : TotallyUnimodular A)
    (h : Best (system A l u) (rhs b l u) c x) {v : Fractions n}
    (e : repair s (system A l u) (rhs b l u) c x 1 = .fractions v) :
    intVec ℚ (point n (.fractions v)) = v.val := by
  have hv := corner (refineBest s ok (extended h)) (extended_weight _ _)
  obtain ⟨z,hz⟩ := vertexInt ht hv
  obtain ⟨X,hX,ex⟩ := display_ok hv Nat.one_pos
  have f : X.val = v.val := values (hX.symm.trans e)
  simp only [Nat.cast_one,one_smul,f] at ex
  have he := hz.trans ex.symm
  rw [point,decode_exact]
  ext i
  rw [intVec,Intervals.floor_eq,← he]
  simp [intVec,toReal,ratVec]

def status (s : LPSolver) (A : Mat ℤ p n) (b : Vec ℤ p) (l u : Vec (Option ℤ) n)
    (c : Fractions n) :=
  result s (system A l u) (whole (rhs b l u)) (opposite c)

theorem integralReply (ok : LPCorrect s) (ht : TotallyUnimodular A)
    {v : Fractions n} {y : Value} {t : Bool}
    (e : status s A b l u w = package true t (.pair (.fractions v) y)) :
    intVec ℚ (point n (.fractions v)) = v.val := by
  have h := call_valid ok (overQ (system A l u)) (intVec ℚ (rhs b l u))
    (intVec ℚ (clearVec (opposite w)))
  simp only [status,result,cleared_one,product_one] at e
  rcases h with ⟨tag,_⟩|⟨tag,hx,hy,he,hv,hb⟩|⟨tag,hx,_⟩
  · simp [tag,package] at e
  · rw [ite_eq_right (by omega),ite_eq_left tag] at e
    exact repairIntegral ok ht (optima hx ((dualQ _).mpr ⟨hy,he⟩) (hv.trans hb.symm)).1
      (Value.pair.inj (Value.pair.inj e).2).1
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at e
  exact repairIntegral ok ht (best_zero hx) (Value.pair.inj (Value.pair.inj e).2).1

theorem limitsQ (l : Vec (Option ℤ) n) (x : Vec ℚ n) (i) :
    (overQ (limits l) *ᵥ x) i = if (l i).isSome then x i else 0 := by
  rw [limits,diagonalQ]
  cases l i <;> simp

theorem negativeQ {x : Vec ℚ n} :
    overQ (-A) *ᵥ x ≤ intVec ℚ (-b) ↔ intVec ℚ b ≤ overQ A *ᵥ x := by
  have e : intVec ℚ (-b) = -intVec ℚ b := by ext;simp [intVec]
  have f : overQ (-A) = -overQ A := by ext;simp [overQ]
  rw [e,f,neg_mulVec,neg_le_neg_iff]

variable {G : Type} [AddCommGroup G] (P : Instance p n G)
def mat := system P.T P.lower P.upper
def target := rhs P.b P.lower P.upper
theorem relaxed {x : Vec ℚ n} :
    overQ (mat P) *ᵥ x ≤ intVec ℚ (target P) ↔ P.Relaxed x := by
  rw [mat,target,system,rhs,join_le,join_le,join_le,negativeQ,negativeQ,← le_antisymm_iff]
  apply and_congr_right
  intro _
  apply and_congr <;> apply forall_congr' <;> intro i
  · cases e : P.lower i <;> simp [limitsQ,e,ends,intVec]
  cases e : P.upper i <;> simp [limitsQ,e,ends,intVec]

theorem homogeneous {d : Vec ℚ n} (h : overQ (mat P) *ᵥ d ≤ 0) :
    overQ P.T *ᵥ d = 0 ∧ (∀ j l, P.lower j = some l → 0 ≤ d j) ∧
      (∀ j u, P.upper j = some u → d j ≤ 0) := by
  have z (k : ℕ) : intVec ℚ (0 : Vec ℤ k) = 0 := by ext;simp [intVec]
  have split {m p} {A : Mat ℤ p n} {B : Mat ℤ m n} :
      overQ (stack A B) *ᵥ d ≤ 0 ↔ overQ A *ᵥ d ≤ 0 ∧ overQ B *ᵥ d ≤ 0 := by
    have w := join_le (A := A) (C := B) (x := d) (b := 0) (d := 0)
    have e : Fin.append (0 : Vec ℤ p) (0 : Vec ℤ m) = 0 := by
      ext i;cases i using Fin.addCases <;> simp
    rwa [e,z,z,z] at w
  have neg {p} (A : Mat ℤ p n) : overQ (-A) *ᵥ d ≤ 0 ↔ 0 ≤ overQ A *ᵥ d := by
    have w := negativeQ (A := A) (x := d) (b := 0)
    rwa [neg_zero,z] at w
  rw [mat,system,split,split,split,neg,neg,← le_antisymm_iff] at h
  refine ⟨h.1,fun j l e ↦ ?_,fun j u e ↦ ?_⟩
  · simpa [limitsQ,e] using h.2.1 j
  simpa [limitsQ,e] using h.2.2 j

end GroupOptimization.GroupConstrainedIP.Displacement
