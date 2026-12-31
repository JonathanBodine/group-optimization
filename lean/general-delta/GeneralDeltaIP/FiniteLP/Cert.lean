import GeneralDeltaChallenges.FiniteLP
import GeneralDeltaIP.PriceLP.Encoding
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Replies

/-! # Clearing both optimal solutions

The product of the denominators in each array gives its own positive
scale. Equality of the two rational objectives becomes an integral
identity after multiplying by both scales.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FiniteLP

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM.Machine Gain.PriceLP

variable {m n : ℕ}

def witness (x : Fractions n) (y : Fractions m) : Witness (Fin m) (Fin n) :=
  ⟨factor x, factor y, clearVec x, clearVec y⟩

private theorem dot_clear (c : Vec ℤ n) (x : Fractions n) :
    ((c ⬝ᵥ clearVec x : ℤ) : ℚ) = (factor x : ℚ) * (intVec ℚ c ⬝ᵥ x.val) := by
  rw [← smul_eq_mul, ← dotProduct_smul, ← cleared]
  simp [dotProduct, intVec]

theorem certify (P : Problem (Fin m) (Fin n)) (x : Fractions n) (y : Fractions m)
    (pr : overQ P.A *ᵥ x.val ≤ intVec ℚ P.b) (nn : 0 ≤ y.val)
    (du : (overQ P.A)ᵀ *ᵥ y.val = intVec ℚ P.c)
    (eq : intVec ℚ P.c ⬝ᵥ x.val = intVec ℚ P.b ⬝ᵥ y.val) :
    P.Cert (witness x y) := by
  refine ⟨positive x, positive y, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := castVec P.A (clearVec x)
    rw [cleared, mulVec_smul] at h
    have hi := (congrFun h i).trans_le (mul_le_mul_of_nonneg_left (pr i) (posQ x).le)
    change ((P.A *ᵥ clearVec x) i : ℚ) ≤ (factor x : ℚ) * (P.b i : ℚ) at hi
    change (P.A *ᵥ clearVec x) i ≤ (factor x : ℤ) * P.b i
    exact_mod_cast hi
  · intro i
    have hi : 0 ≤ (clearVec y i : ℚ) :=
      (mul_nonneg (posQ y).le (nn i)).trans_eq (congrFun (cleared y) i).symm
    change 0 ≤ clearVec y i
    exact_mod_cast hi
  · have h := castVec P.Aᵀ (clearVec y)
    rw [cleared, mulVec_smul, show overQ P.Aᵀ = (overQ P.A)ᵀ from rfl, du] at h
    funext j
    have hj : ((P.Aᵀ *ᵥ clearVec y) j : ℚ) = (factor y : ℚ) * (P.c j : ℚ) := congrFun h j
    change (P.Aᵀ *ᵥ clearVec y) j = (factor y : ℤ) * P.c j
    exact_mod_cast hj
  · have h : (factor y : ℚ) * ((P.c ⬝ᵥ clearVec x : ℤ) : ℚ) =
        (factor x : ℚ) * ((P.b ⬝ᵥ clearVec y : ℤ) : ℚ) := by
      rw [dot_clear, dot_clear, eq, mul_left_comm]
    unfold witness
    exact_mod_cast h

theorem decode (P : Problem (Fin m) (Fin n)) (ok : P.Ok) {out : Value}
    (h : LPReply P.A (rhs P.b).val (rhs P.c).val out) :
    ∃ (x : Fractions n) (y : Fractions m),
      out = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions x) (.fractions y)) ∧
      P.Cert (witness x y) := by
  rw [rhs_val, rhs_val] at h
  rcases h with ⟨_,_,hf⟩ | ⟨_,z,_,_,hz,hp⟩ | ⟨x,y,he,pr,nn,du,eq,_⟩
  · exact (noPoint hf ok.1).elim
  · exact (hp.not_ge (ok.2 z.val hz)).elim
  exact ⟨x,y,he,certify P x y pr nn du eq⟩

end GroupOptimization.GeneralDeltaIP.FiniteLP
