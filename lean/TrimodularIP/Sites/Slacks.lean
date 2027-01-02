import TrimodularIP.Sites.UnitMinimum

/-! # Counting the positive-bound inequalities in a cancellation -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S T : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

def UnitForm (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (P : Form n) :=
  (∃ d, P = position D d) ∨ (∃ j k, P = centered F j - centered F k) ∨
    ∃ j k l, P = centered F j + centered F k + centered F l

def atom (a : Index ι κ) : Index ι κ → ℤ := Pi.single a 1

omit [Fintype ι] [Fintype κ] in
theorem atom_nn (a : Index ι κ) : 0 ≤ atom a := by
  intro b
  change (0:ℤ) ≤ atom a b
  by_cases h : b = a <;> simp [atom,h]

omit [Fintype ι] [Fintype κ] in
theorem atom_real (a : Index ι κ) : realVec (atom a) = Pi.single a 1 := by
  ext j; simp [atom,Pi.single_apply]

theorem atom_beta (a : Index ι κ) : beta (atom a) = rhs a := by
  rw [beta,atom_real,single_dotProduct,one_mul]

theorem atom_read (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (a : Index ι κ)
    (x : Fin n → ℝ) : reading D F (atom a) x = (rows D F *ᵥ x) a := by
  rw [reading,atom_real,single_dotProduct,one_mul]

theorem beta_add (q t : Index ι κ → ℤ) : beta (q+t) = beta q + beta t := by
  rw [beta,realVecAdd,add_dotProduct];rfl

theorem read_add (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (q t : Index ι κ → ℤ) (x : Fin n → ℝ) :
    reading D F (q+t) x = reading D F q x + reading D F t x := by
  rw [reading,realVecAdd,add_dotProduct];rfl

theorem beta_nn (hq : 0 ≤ q) : 0 ≤ beta q :=
  sum_nonneg fun a _ ↦ mul_nonneg
    (show 0 ≤ realVec q a by simpa using (show 0 ≤ q a from hq a)) (rhs_nonneg _)

theorem lower_only (F : Matrix κ (Fin n) ℝ) (hq : 0 ≤ q) (hb : beta q = 0)
    (hx : 0 ≤ realMat D *ᵥ x) : reading D F q x ≤ 0 := by
  have hn (a) : 0 ≤ realVec q a * rhs a :=
    mul_nonneg (show 0 ≤ realVec q a by simpa using (show 0 ≤ q a from hq a)) (rhs_nonneg _)
  have hz (a) : realVec q a * rhs a = 0 := (sum_eq_zero_iff_of_nonneg
    (fun a _ ↦ hn a)).mp hb a (mem_univ a)
  apply sum_nonpos
  intro a _
  rcases mul_eq_zero.mp (hz a) with he|he
  · rw [he,zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ realVec q a by
    simpa using (show 0 ≤ q a from hq a))
  rw [eval]
  rcases a with ⟨i|i,b⟩ <;> cases b <;> norm_num [rhs] at he
  exact neg_nonpos.mpr (hx i)

theorem peel_positive (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (hq : 0 ≤ q) (hb : 0 < beta q) :
    ∃ t : Index ι κ → ℤ, 0 ≤ t ∧ ∃ P : Form n,
      (∀ x, reading D F q x = P x + reading D F t x) ∧
      ((beta q = 1 + beta t ∧ ∃ d, P = position D d) ∨
       (beta q = 2/3 + beta t ∧ ∃ j, P = -centered F j) ∨
       (beta q = 1/3 + beta t ∧ ∃ j, P = centered F j)) := by
  have ha : ∃ a, 0 < q a ∧ 0 < rhs a := by
    by_contra! hn
    apply hb.not_ge
    apply sum_nonpos
    intro a _
    rcases (show 0 ≤ q a from hq a).eq_or_lt with e|e
    · simp [← e]
    exact mul_nonpos_of_nonneg_of_nonpos (by simpa using e.le) (hn a e)
  obtain ⟨a,ha,hs⟩ := ha
  let t := q - atom a
  have ht : 0 ≤ t := by
    apply sub_nonneg.mpr
    intro i
    by_cases hi : i = a
    · subst i;simp [atom];omega
    simpa [atom,hi] using (show 0 ≤ q i from hq i)
  have he : q = atom a + t := by simp [t]
  have hbe : beta q = rhs a + beta t := by rw [he,beta_add,atom_beta]
  refine ⟨t,ht,row (rows D F a),fun x ↦ ?_,?_⟩
  · rw [he,read_add,atom_read];rfl
  rcases a with ⟨i|i,b⟩
  · cases b
    · norm_num [rhs] at hs
    exact .inl ⟨hbe,i,rfl⟩
  cases b
  · exact .inr (.inr ⟨hbe,i,by apply LinearMap.ext;intro x;exact eval D F x (.inr i,false)⟩)
  exact .inr (.inl ⟨hbe,i,by rw [centered,neg_neg];rfl⟩)

def Dominates (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (q : Index ι κ → ℤ) (P : Form n) :=
  ∀ x, 0 ≤ realMat D *ᵥ x → reading D F q x ≤ P x

end Projection
end GroupOptimization.TrimodularIP.Sites
