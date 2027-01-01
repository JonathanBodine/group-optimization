import GeneralDeltaChallenges.AstraWalksSpecial
import GeneralDeltaIP.FlowEquality.Partial
import GeneralDeltaIP.FlowEquality.Derive

/-! # Detecting an edge through differentiation -/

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

theorem positiveTerm {J : Type} {M : Set J} {d : Diff J ℂ}
    (R : Rational.Expansion M d) (z : R.domain) (i : M)
    (h : ¬ NoTerm (R.series z) i) : d i.val z.val ≠ 0 := by
  intro eq
  apply h
  obtain ⟨a,b⟩ := R.derivative z i
  have m : (⟨_,a⟩ : R.domain) = 0 := Subtype.ext eq
  rw [m,map_zero] at b
  intro n hn
  have e := congrArg (MvPowerSeries.coeff (n - Finsupp.single i 1)) b.symm
  rw [MvPowerSeries.coeff_pderiv,map_zero,Finsupp.sub_add_single_one_cancel hn] at e
  exact (mul_eq_zero.mp e).resolve_right (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

theorem variation {U E : Type} {d : Diff (E ⊕ U) ℂ} (hd : Partial d) :
    Equality.Basis (V := U) (I := E) d := by
  intro i j
  change d i (liftP (MvPolynomial.X j)) = _
  rw [hd]
  by_cases eq : j = i
  · subst j
    simp
  rw [MvPolynomial.pderiv_X_of_ne eq,map_zero,ite_eq_right (Ne.symm eq)]

theorem reaches {U : Type} [Fintype U] [DecidableEq U] {K : Type} [Field K]
    [Algebra ℂ K] (d : Derivation ℂ K K) (A : Matrix U U K) (unit : IsUnit A.det)
    (u v : U) (c : K) (formula : A.map d = alt u v c) {x y : U}
    (h : d (A⁻¹ x y) ≠ 0) :
    (A⁻¹ x u ≠ 0 ∧ A⁻¹ v y ≠ 0) ∨ (A⁻¹ x v ≠ 0 ∧ A⁻¹ u y ≠ 0) := by
  change A⁻¹.map d x y ≠ 0 at h
  rw [derive_inv d A unit,formula,Matrix.neg_apply,neg_ne_zero,Matrix.mul_apply] at h
  obtain ⟨b,_,m⟩ := exists_ne_zero_of_sum_ne_zero h
  have na := left_ne_zero_of_mul m
  rw [Matrix.mul_apply] at na
  obtain ⟨a,_,k⟩ := exists_ne_zero_of_sum_ne_zero na
  by_cases e : u = a ∧ v = b
  · obtain ⟨rfl,rfl⟩ := e
    exact .inl ⟨left_ne_zero_of_mul k,right_ne_zero_of_mul m⟩
  by_cases q : u = b ∧ v = a
  · obtain ⟨rfl,rfl⟩ := q
    exact .inr ⟨left_ne_zero_of_mul k,right_ne_zero_of_mul m⟩
  simp [alt,e,q] at k

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports