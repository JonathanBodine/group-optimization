import GeneralDeltaIP.AstraWalks.RankMap

/-! # Specialization is a ring homomorphism on the regular ring -/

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

variable {J U W K : Type} [Field K] {M : Set J}

def res (K : Type) [Field K] (M : Set J) : Local K M →+* Rat J K :=
  (algebraMap (other K M) (Rat J K)).comp (MvPowerSeries.constantCoeff.comp (series K M))

def sends (M : Set J) (x y : Rat J K) :=
  ∃ u : Local K M, u.val = x ∧ res K M u = y

theorem onVariable (M : Set J) (a : Poly J K) : sends M (liftP a) (zeta K M a) := by
  refine ⟨⟨_,Rational.poly a⟩,rfl,?_⟩
  change ((MvPowerSeries.constantCoeff (series K M ⟨_,_⟩) : other K M) : Rat J K) = _
  rw [onPoly,coeff0]
  rfl

theorem sends_const (M : Set J) (x : K) :
    sends M (algebraMap K (Rat J K) x) (algebraMap K (Rat J K) x) := by
  have e := onVariable M (MvPolynomial.C x)
  rw [eval_C] at e
  rw [IsScalarTower.algebraMap_apply K (Poly J K) (Rat J K)]
  exact e

theorem of_eval {x y : Rat J K} (h : evaluates M x y) : sends M x y := by
  let z : Local K M := ⟨x,eval_reg h⟩
  obtain ⟨a,b,n,u,v⟩ := h
  have e := congrArg MvPowerSeries.constantCoeff
    (Rational.law (x := z) (p := a) (q := b) ⟨n,u⟩)
  rw [map_mul,coeff0,coeff0] at e
  have nz' : ((MvPolynomial.constantCoeff (separate K M b) : other K M) : Rat J K) ≠ 0 :=
    fun r ↦ n (Subtype.ext r)
  refine ⟨z,rfl,mul_right_cancel₀ nz' ?_⟩
  rw [v]
  exact congrArg Subtype.val e

variable {x₁ x₂ y₁ y₂ : Rat J K}

theorem sends.sub (h : sends M x₁ y₁) (k : sends M x₂ y₂) :
    sends M (x₁ - x₂) (y₁ - y₂) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨u-v,rfl,map_sub _ _ _⟩

theorem sends.mul (h : sends M x₁ y₁) (k : sends M x₂ y₂) :
    sends M (x₁ * x₂) (y₁ * y₂) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨u*v,rfl,map_mul _ _ _⟩

theorem rankSpecial [Fintype U] [Fintype W] {A B : Matrix U W (Rat J K)}
    (h : ∀ i j, sends M (A i j) (B i j)) : B.rank ≤ A.rank := by
  choose z a b using h
  have e : A = (Matrix.of z).map (localRing K M).subtype := Matrix.ext fun i j ↦ (a i j).symm
  have d : B = (Matrix.of z).map (res K M) := Matrix.ext fun i j ↦ (b i j).symm
  rw [e,d]
  exact rankEval _ _ Subtype.val_injective _

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports