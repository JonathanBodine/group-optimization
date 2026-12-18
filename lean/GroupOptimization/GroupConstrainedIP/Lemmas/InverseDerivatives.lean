import GroupOptimization.GroupConstrainedIP.Lemmas.CharacterSums

/-!
# Derivatives of the restricted inverse

Differentiating a matrix identity between a left and a right null vector
annihilates the derivatives of both vectors. A single variable of the
generic matrix changes one entry, so the result factors as two sums.
-/

noncomputable section

namespace GroupOptimization.GroupConstrainedIP
open GainGraphs Matrix
open scoped Classical

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G]

/-- Equations (7.2) and (7.3). The product pᵢ^η sⱼ^η from the two null vectors. -/
def nullProduct (D : GainMultidigraph V E G) (A B : Finset V) (η : AddChar G ℂ)
    (a : A → FunctionFieldOfGraph V E) (b : B → FunctionFieldOfGraph V E) (u v : V) :=
  let T := (Ψ D η)⁻¹
  (∑ i : A, a i * T i.val u) * ∑ j : B, T v j.val * b j

namespace Borders

private theorem extendDerivation {R S F : Type*} [CommRing R] [CommRing S] [Field F]
    [Algebra R S] [Algebra S F] [Algebra R F] [IsScalarTower R S F] [IsFractionRing S F]
    (d : Derivation R S S) :
    ∃ δ : Derivation R F F, ∀ f, δ (algebraMap S F f) = algebraMap S F (d f) := by
  let : Algebra.FormallyEtale S F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  let d' : Derivation R S F := (Algebra.linearMap S F).compDer d
  let L := d'.liftKaehlerDifferential.liftBaseChange F
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S F
  refine ⟨(L.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D R F), ?_⟩
  intro f
  change L (e.symm (KaehlerDifferential.D R F (algebraMap S F f))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [L, d']

private theorem matrix_deriv_mul {F R I J M : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [Fintype J] (d : Derivation R F F) (A : Matrix I J F) (B : Matrix J M F) :
    (A * B).map d = A.map d * B + A * B.map d := by
  ext i j
  simp [Matrix.mul_apply, map_sum, Derivation.leibniz, Finset.sum_add_distrib,
    smul_eq_mul, mul_comm, add_comm]

variable (D : GainMultidigraph V E G) (A B : Finset V)
    (χ : AddChar G ℂ) (δ : Derivation ℂ (FunctionFieldOfGraph V E) (FunctionFieldOfGraph V E))

private theorem inverse_deriv :
    ((Ψ D χ)⁻¹).map δ = -((Ψ D χ)⁻¹ * (Ψ D χ).map δ * (Ψ D χ)⁻¹) := by
  let A := Ψ D χ
  have h : IsUnit A.det := isUnit_iff_ne_zero.mpr (nonsingular D χ)
  have hder := matrix_deriv_mul δ A A⁻¹
  rw [Matrix.mul_nonsing_inv _ h] at hder
  have hone : (1 : Matrix V V (FunctionFieldOfGraph V E)).map δ = 0 := by
    ext i j
    simp [Matrix.one_apply, apply_ite]
  rw [hone] at hder
  have hneg := eq_neg_of_add_eq_zero_right hder.symm
  have hm := congrArg (fun M ↦ A⁻¹ * M) hneg
  change A⁻¹.map δ = -(A⁻¹ * A.map δ * A⁻¹)
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h] using hm

private theorem product_deriv (a : A → FunctionFieldOfGraph V E) (b : B → FunctionFieldOfGraph V E)
    (u v : V) (c : FunctionFieldOfGraph V E)
    (hd : ∀ i j, δ (Ψ D χ i j) = if u = i ∧ v = j then c else 0) :
    (∑ j : B, (∑ i : A, a i * δ (linkageMatrix D A B χ i j)) * b j) =
      -c * nullProduct D A B χ a b u v := by
  have h (i : A) (j : B) : δ (linkageMatrix D A B χ i j) =
      -c * (((Ψ D χ)⁻¹) i.val u * ((Ψ D χ)⁻¹) v j.val) := by
    have h₀ := congrFun (congrFun (inverse_deriv D χ δ) i.val) j.val
    change δ (linkageMatrix D A B χ i j) = _ at h₀
    rw [h₀]
    simp [Matrix.mul_apply, hd, ite_and, ite_mul,
      mul_comm, mul_assoc]
  simp only [h, nullProduct, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem null_identity (a : A → FunctionFieldOfGraph V E) (b : B → FunctionFieldOfGraph V E)
    (ha : a ᵥ* (linkageMatrix D A B 1 - linkageMatrix D A B χ) = 0)
    (hb : (linkageMatrix D A B 1 - linkageMatrix D A B χ) *ᵥ b = 0)
    (u v : V) (c : AddChar G ℂ → FunctionFieldOfGraph V E)
    (hd : ∀ η i j, δ (Ψ D η i j) = if u = i ∧ v = j then c η else 0) :
    -(c 1) * nullProduct D A B 1 a b u v = -(c χ) * nullProduct D A B χ a b u v := by
  let Z := linkageMatrix D A B 1 - linkageMatrix D A B χ
  let P : Matrix Unit A (FunctionFieldOfGraph V E) := Matrix.of fun _ ↦ a
  let Q : Matrix B Unit (FunctionFieldOfGraph V E) := Matrix.of fun j _ ↦ b j
  have hp : P * Z = 0 := Matrix.ext fun _ j ↦ congrFun ha j
  have hq : Z * Q = 0 := Matrix.ext fun i _ ↦ congrFun hb i
  have hder := congrArg (fun M ↦ M * Q) (matrix_deriv_mul δ P Z)
  rw [hp, Matrix.add_mul, Matrix.mul_assoc _ Z, hq, Matrix.mul_zero, zero_add] at hder
  have hz : P * Z.map δ * Q = 0 := by
    rw [← hder]
    simp
  have h := congrFun (congrFun hz () ) ()
  rw [← product_deriv D A B 1 δ a b u v _ (hd 1), ← product_deriv D A B χ δ a b u v _ (hd χ)]
  apply sub_eq_zero.mp
  simpa only [P, Q, Z, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.sub_apply, map_sub, mul_sub, sub_mul, Finset.sum_sub_distrib, Matrix.zero_apply] using h

theorem arc (a : A → FunctionFieldOfGraph V E) (b : B → FunctionFieldOfGraph V E)
    (ha : a ᵥ* (linkageMatrix D A B 1 - linkageMatrix D A B χ) = 0)
    (hb : (linkageMatrix D A B 1 - linkageMatrix D A B χ) *ᵥ b = 0) (e : E) :
    nullProduct D A B 1 a b (D.tail e) (D.head e) =
      algebraMap ℂ (FunctionFieldOfGraph V E) (χ (D.gain e)) *
        nullProduct D A B χ a b (D.tail e) (D.head e) := by
  obtain ⟨d,hd⟩ := extendDerivation (F := FunctionFieldOfGraph V E)
    (MvPolynomial.pderiv (Sum.inl e : E ⊕ V) (R := ℂ))
  let c := fun η : AddChar G ℂ ↦ -algebraMap ℂ (FunctionFieldOfGraph V E) (η (D.gain e))
  suffices hh : ∀ η i j, d (Ψ D η i j) = if D.tail e = i ∧ D.head e = j then c η else 0 by
    simpa [c] using null_identity D A B χ d a b ha hb (D.tail e) (D.head e) c hh
  intro η i j
  have term (a : E) : MvPolynomial.pderiv (Sum.inl e : E ⊕ V)
      (if D.tail a = i ∧ D.head a = j then MvPolynomial.X (.inl a) * MvPolynomial.C (η (D.gain a))
        else 0) =
      if a = e then (if D.tail e = i ∧ D.head e = j then MvPolynomial.C (η (D.gain e))
        else 0) else 0 := by
    by_cases he : a = e
    · subst a
      by_cases ht : D.tail e = i ∧ D.head e = j <;> simp [ht]
    · by_cases ht : D.tail a = i ∧ D.head a = j <;> simp [he,ht]
  simp only [Ψ, Matrix.of_apply, hd, map_sub, map_sum, term]
  by_cases h : D.tail e = i ∧ D.head e = j
  · simp [apply_ite,h,c]
    rfl
  · simp [apply_ite,h]

theorem vertex (a : A → FunctionFieldOfGraph V E) (b : B → FunctionFieldOfGraph V E)
    (ha : a ᵥ* (linkageMatrix D A B 1 - linkageMatrix D A B χ) = 0)
    (hb : (linkageMatrix D A B 1 - linkageMatrix D A B χ) *ᵥ b = 0) (v : V) :
    nullProduct D A B 1 a b v v = nullProduct D A B χ a b v v := by
  obtain ⟨d,hd⟩ := extendDerivation (F := FunctionFieldOfGraph V E)
    (MvPolynomial.pderiv (Sum.inr v : E ⊕ V) (R := ℂ))
  suffices hh : ∀ η i j, d (Ψ D η i j) = if v = i ∧ v = j then 1 else 0 by
    simpa using null_identity D A B χ d a b ha hb v v (fun _ ↦ 1) hh
  intro η i j
  by_cases he : v = i
  · subst i
    simp [Ψ, hd, apply_ite, map_sum]
  · simp [Ψ, hd, apply_ite, map_sum, he, Ne.symm he]

end Borders
end GroupOptimization.GroupConstrainedIP
