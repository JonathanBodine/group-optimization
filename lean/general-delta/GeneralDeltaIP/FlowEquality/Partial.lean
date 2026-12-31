import GeneralDeltaChallenges.FlowEqualityVariation
import GeneralDeltaIP.FlowEquality.Derive
import GeneralDeltaIP.FlowEquality.Compare

/-! # Single-edge variations of the inverse adjacency matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset GainGraphs
open scoped Classical

variable {V I : Type} {δ : I ⊕ V → Var V I}

theorem basis_exists (V I : Type) : ∃ δ : I ⊕ V → Var V I, Basis δ := by
  obtain ⟨d,h⟩ := exists_liftsPDeriv V I
  exact ⟨d,fun e j ↦ by simp [variableAt,h e,MvPolynomial.pderiv_X,Pi.single_apply,eq_comm]⟩

theorem derive_const (d : Var V I) (z : ℂ) : d (fieldConst V I z) = 0 := by
  change d (algebraMap ℂ (Fn V I) z) = 0
  simp

variable [Fintype V] [Fintype I]

theorem derive_generic (d : Var V I) (f : I → Dart V) (c : I ⊕ V → ℂ) :
    (generic f c).map d = adjacency f (fun e ↦ d (variableAt e) * fieldConst V I (c e)) := by
  rw [generic_eq]
  ext x y
  simp only [Matrix.map_apply,adjacency,Matrix.sum_apply,alt,of_apply,map_sum,map_sub,map_mul]
  apply sum_congr rfl
  intro e _
  have eq : d (variableAt e * fieldConst V I (c e)) =
      d (variableAt e) * fieldConst V I (c e) := by
    simp [Derivation.leibniz,derive_const,mul_comm]
  unfold variableAt fieldConst at eq
  split_ifs <;> simp [eq,variableAt,fieldConst]

theorem partial_generic (basis : Basis δ) (f : I → Dart V)
    (c : I ⊕ V → ℂ) (e : I ⊕ V) :
    (generic f c).map (δ e) = alt (leftEnd f e) (rightEnd f e) (fieldConst V I (c e)) := by
  rw [derive_generic,adjacency,sum_eq_single e]
  · simp [basis e]
  · intro j _ ne
    ext
    simp [basis e,Ne.symm ne,alt]
  simp

variable {K U : Type} [Field K] [Fintype U]

theorem skew_inverse [DecidableEq U] (A : Matrix U U K) (sk : Aᵀ = -A) (unit : IsUnit A.det) :
    (A⁻¹)ᵀ = -A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,sk]
  exact Matrix.inv_eq_left_inv (by simp [A.nonsing_inv_mul unit])

theorem wrap_alt (A : Matrix U U K) (sk : Aᵀ = -A) (x y : U) (c : K) :
    -(A * alt x y c * A) = c • wedge (A.col x) (A.col y) := by
  ext i j
  have e (a b) : A a b = -A b a := congrArg (fun N ↦ N b a) sk
  have aux (v) : (A * alt x y c) i v =
      A i x * (if y = v then c else 0) - A i y * (if x = v then c else 0) := by
    simp [Matrix.mul_apply,alt,ite_and,mul_sub,mul_ite,sum_sub_distrib]
  rw [Matrix.neg_apply,Matrix.mul_apply]
  simp only [aux,sub_mul,Finset.sum_sub_distrib]
  simp [mul_ite,ite_mul,wedge,vecMulVec_apply,e x j,e y j]
  ring

theorem partial_inv (basis : Basis δ) (f : I → Dart V)
    (c : I ⊕ V → ℂ) (one : ∀ v, c (.inr v) = 1) (e : I ⊕ V) :
    (inv f c).map (δ e) = fieldConst V I (c e) •
      wedge ((inv f c).col (leftEnd f e)) ((inv f c).col (rightEnd f e)) := by
  rw [inv,derive_inv _ _ (generic_unit f c one),partial_generic basis]
  exact wrap_alt _ (skew_inverse _ (generic_skew f c) (generic_unit f c one)) _ _ _

end GroupOptimization.GeneralDeltaIP.Flow.Equality
