import GeneralDeltaChallenges.AstraWalksSpecial
import GeneralDeltaIP.AstraWalks.Rational

/-! # Evaluating the adjugate formula when the specialized determinant survives -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Rational
variable {O : Finset (I ⊕ P)}

variable {J U K : Type} [Field K] {M : Set J}

def zeta (K : Type) [Field K] (M : Set J) : Poly J K →+* Rat J K :=
  (algebraMap (other K M) (Rat J K)).comp
    (MvPolynomial.constantCoeff.comp (separate K M).toRingHom)

theorem eval_X (K : Type) [Field K] (M : Set J) (i : J) :
    zeta K M (MvPolynomial.X i) = if i ∈ M then 0 else liftP (MvPolynomial.X i) := by
  change (algebraMap (other K M) (Rat J K)) (MvPolynomial.constantCoeff (separate K M _)) = _
  rw [split_X,splitVar]
  split
  · simp
  rw [MvPolynomial.constantCoeff_C]
  rfl

theorem eval_C (M : Set J) (x : K) :
    zeta K M (MvPolynomial.C x) = liftP (MvPolynomial.C x) := by
  change (algebraMap (other K M) (Rat J K)) (MvPolynomial.constantCoeff (separate K M _)) = _
  rw [split_C,MvPolynomial.constantCoeff_C]
  exact IsScalarTower.algebraMap_apply K (Poly J K) (Rat J K) x

theorem eval_inv [Fintype U] [DecidableEq U] (A : Matrix U U (Poly J K))
    (h : IsUnit (A.map liftP).det) (k : IsUnit (A.map (zeta K M)).det) (x y : U) :
    evaluates M ((A.map liftP)⁻¹ x y) ((A.map (zeta K M))⁻¹ x y) := by
  have law (e : Poly J K →+* Rat J K) (u : IsUnit (A.map e).det) :
      (A.map e)⁻¹ x y * e A.det = e (A.adjugate x y) := by
    rw [show e A.det = (A.map e).det from e.map_det A,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
      mul_right_comm,inv_mul_cancel₀ u.ne_zero,one_mul]
    exact congrArg (fun N ↦ N x y) (e.map_adjugate A).symm
  refine ⟨_,_,?_,law liftP h,law (zeta K M) k⟩
  intro zero
  have n : zeta K M A.det = 0 := by
    change ((MvPolynomial.constantCoeff (separate K M A.det) : other K M) : Rat J K) = 0
    rw [zero]
    rfl
  exact k.ne_zero ((RingHom.map_det (zeta K M) A).symm.trans n)

theorem eval_reg {x y : Rat J K} (h : evaluates M x y) : regular M x := by
  obtain ⟨a,b,n,e,_⟩ := h
  exact ⟨a,b,n,e⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
