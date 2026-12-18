import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import Challenges.GroupConstrainedIP.Lemmas.RowData

/-! # Signed row copies for two-sided inequalities -/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix Polyhedra Certificates
open scoped Classical

section
variable {p n B : ℕ}
def SignedRows.signed {α : Type} [Zero α] [Neg α]
    (l r : Vec (Option ℤ) p) (f : Vec α p) :=
  Fin.append (fun i ↦ if (r i).isSome then f i else 0)
    (fun i ↦ if (l i).isSome then -f i else 0)

def SignedRows.rhs (l r : Vec (Option ℤ) p) : Vec ℤ (p+p) :=
  Fin.append (fun i ↦ (r i).getD 0) (fun i ↦ -(l i).getD 0)

theorem SignedRows.ends (l r : Vec (Option ℤ) p)
    (A : Mat ℤ p n) (u : Vec ℤ p) (x : Vec ℤ n) (t : ℤ) (dir : Bool) :
    (∀ i, SignedRows.signed l r (fun i ↦ A i) i ⬝ᵥ x +
      t * SignedRows.signed l r u i ≤ (if dir then 0 else SignedRows.rhs l r i)) ↔
    (if dir then Recedes l r else Within l r) (A *ᵥ x + t • u) := by
  have low (i : Fin p) :
      (if (l i).isSome then -A i else 0) ⬝ᵥ x + t * (if (l i).isSome then -u i else 0) ≤
        (if dir then 0 else -(l i).getD 0) ↔
      ∀ b, l i = some b → (if dir then 0 else b) ≤ (A *ᵥ x + t • u) i := by
    cases dir <;> cases l i <;> simp [mulVec]
    all_goals rw [show (fun j ↦ A i j) = A i from rfl]; omega
  have high (i : Fin p) :
      (if (r i).isSome then A i else 0) ⬝ᵥ x + t * (if (r i).isSome then u i else 0) ≤
        (if dir then 0 else (r i).getD 0) ↔
      ∀ b, r i = some b → (A *ᵥ x + t • u) i ≤ (if dir then 0 else b) := by
    cases dir <;> cases r i <;> simp [mulVec]
  simp only [SignedRows.signed,SignedRows.rhs,Fin.forall_fin_add,Fin.append_left,
    Fin.append_right,low,high]
  cases dir <;> exact and_comm

theorem SignedRows.copy {ι κ α : Type} {A : Matrix ι κ ℤ} {U : Matrix α κ ℤ}
    (ha : AllMinors A B)
    (hu : ∀ i, ∃ j, ∃ z : ℤ, z.natAbs ≤ 1 ∧ U i = z • A j) : AllMinors U B := by
  choose f z hz he using hu
  intro r I J
  have eq : U.submatrix I J = of fun i j ↦ z (I i) * (A.submatrix (f ∘ I) J) i j := by
    ext i j
    exact congrFun (he _) _
  rw [eq,det_mul_column (fun i ↦ z (I i)) (A.submatrix (f ∘ I) J),Int.natAbs_mul,Int.natAbs_prod]
  have hp : (∏ i, (z (I i)).natAbs) ≤ 1 :=
    (Finset.prod_le_prod (s := Finset.univ) (g := fun _ ↦ (1 : ℕ)) fun i _ ↦ hz (I i)).trans
      (by simp)
  exact (Nat.mul_le_mul hp (ha _ _ _)).trans (by simp)

theorem SignedRows.copies (l r : Vec (Option ℤ) p) (A : Mat ℤ p n) :
    ∀ i, ∃ j, ∃ z : ℤ, z.natAbs ≤ 1 ∧
      SignedRows.signed l r (fun i ↦ A i) i = z • A j := by
  rw [Fin.forall_fin_add]
  simp only [SignedRows.signed,Fin.append_left,Fin.append_right]
  constructor
  · intro i
    split
    · exact ⟨i,1,by decide,by simp⟩
    exact ⟨i,0,by decide,by simp⟩
  intro i
  split
  · exact ⟨i,-1,by decide,by simp⟩
  exact ⟨i,0,by decide,by simp⟩

end

section
variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (p i) (n i)} {l r : ∀ i, Vec (Option ℤ) (p i)}
  {u : ∀ i, Vec ℤ (p i)}

theorem SignedRows.signedMat
    (hl : SP E (fun i ↦ .ends (l i))) (hr : SP E (fun i ↦ .ends (r i)))
    (ha : SP E (fun i ↦ .integerMatrix (A i))) (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .integerMatrix (of (SignedRows.signed (l i) (r i) (fun j ↦ A i j)))) := by
  refine Run.concat (U := fun i ↦ Vec ℤ (n i)) (encode := fun _ ↦ Value.integerVector)
    (x := fun i j ↦ if (r i j).isSome then A i j else 0)
    (y := fun i j ↦ if (l i j).isSome then -A i j else 0) ?_ ?_
  · refine ha.len.vec fun D f hj ↦ ?_
    have flag := ((hr.pull f).get (i := fun j ↦ j.2) hj).fst.holds
    exact (flag.ite ((ha.pull f).get (i := fun j ↦ j.2) hj) (hn.zeroHeights.pull f)).congr
      fun i ↦ by split <;> rfl
  refine ha.len.vec fun D f hj ↦ ?_
  have flag := ((hl.pull f).get (i := fun j ↦ j.2) hj).fst.holds
  have neg := negProgram (b := fun j : Steps p ↦ A j.1 j.2)
    ((ha.pull f).get (i := fun j ↦ j.2) hj)
  exact (flag.ite neg (hn.zeroHeights.pull f)).congr fun i ↦ by split <;> rfl

theorem SignedRows.signedVec
    (hl : SP E (fun i ↦ .ends (l i))) (hr : SP E (fun i ↦ .ends (r i)))
    (hu : SP E (fun i ↦ .integerVector (u i))) :
    SP E (fun i ↦ .integerVector (SignedRows.signed (l i) (r i) (u i))) := by
  apply appendProgram
  · refine hu.len.vector fun D f hj ↦ ?_
    have flag := ((hr.pull f).get (i := fun j ↦ j.2) hj).fst.holds
    exact (flag.ite ((hu.pull f).entry hj) (.zeroQ D)).congr fun i ↦ by split_ifs <;> simp_all only [Int.cast_zero,Bool.false_eq_true,↓reduceIte]
  refine hu.len.vector fun D f hj ↦ ?_
  have flag := ((hl.pull f).get (i := fun j ↦ j.2) hj).fst.holds
  exact (flag.ite ((hu.pull f).entry hj).negQ (.zeroQ D)).congr fun i ↦ by split_ifs <;> simp_all only [Int.cast_zero,Int.cast_neg,Bool.false_eq_true,↓reduceIte]

theorem SignedRows.rhsProgram
    (hl : SP E (fun i ↦ .ends (l i))) (hr : SP E (fun i ↦ .ends (r i))) :
    SP E (fun i ↦ .integerVector (SignedRows.rhs (l i) (r i))) := by
  apply appendProgram
  · exact hr.len.vector fun _ f hj ↦ ((hr.pull f).get (i := fun j ↦ j.2) hj).snd
  refine hl.len.vector fun _ f hj ↦ ?_
  exact ((hl.pull f).get (i := fun j ↦ j.2) hj).snd.negQ.congr fun _ ↦ by simp

theorem SignedRows.none (E : Env Ω) : SP E (fun _ ↦ .endpoint none) :=
  ((Run.no E).both (.zeroQ E)).congr fun _ ↦ by simp [Value.endpoint]

theorem SignedRows.double {α : Ω → Type} {a b : ∀ i, α i}
    (enc : ∀ i, α i → Value) (x : SP E (fun i ↦ enc i (a i))) (y : SP E (fun i ↦ enc i (b i))) :
    SP E (fun i ↦ .vec 2 fun j ↦ enc i (![a i,b i] j)) := by
  refine (Run.const E 2).vec fun D l j ↦ ?_
  refine ((j.eq (.zero D)).ite (x.pull l) (y.pull l)).congr ?_
  rintro ⟨i,j⟩
  fin_cases j <;> rfl

end

end GroupOptimization.GroupConstrainedIP
