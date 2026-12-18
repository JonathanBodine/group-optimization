import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictFinish
import Challenges.GroupConstrainedIP.Minimizer

/-!
# Corollary E.4. Finite intervals and improving directions
-/

noncomputable section

namespace GroupOptimization

namespace FiniteBox

open IP Polyhedra Matrix Circuits GroupSFM GroupSFM.Machine

/-- Corollary E.4 supplies a point b and basis vectors v when the flag is true. Otherwise v lists
equation rows and b lists right-hand sides. -/
structure Presentation (basis : Bool) where
  p : ℕ
  n : ℕ
  L : Labelling.{0} n
  lower : Vec (Option ℤ) n
  upper : Vec (Option ℤ) n
  c : Fractions n
  v : Fin p → Fractions n
  b : Fractions (if basis then n else p)

namespace Presentation

variable {basis : Bool} (I : Presentation basis)

/-- Dimension sum in Corollary E.4, including the number of rows or basis vectors. -/
def size := I.p + I.n + I.L.m

/-- The first input bit of Corollary E.4 selects the presentation. A true bit
specifies a point and basis, a false bit equations. Both use the same program. -/
def input : Value :=
  let rows := Value.vec I.p fun i ↦ .fractions (I.v i)
  .pair (.bit basis) (.pair I.L.input (.pair (.ends I.lower) (.pair (.ends I.upper)
    (.pair (.fractions I.c) (.pair rows (.fractions I.b))))))

/-- The subspace U of Corollary E.4 is the equation kernel or the span of the given basis. -/
noncomputable def space : {b : Bool} → (I : Presentation b) → Submodule ℝ (Vec ℝ I.n)
  | false, I => LinearMap.ker (Matrix.of fun i ↦ ratVec ℝ (I.v i).val).mulVecLin
  | true, I => Submodule.span ℝ (Set.range fun i ↦ ratVec ℝ (I.v i).val)

/-- Membership in the given affine space of Corollary E.4 before imposing the box. -/
def affine : {b : Bool} → (I : Presentation b) → Vec ℝ I.n → Prop
  | false, I, x => ∀ i, ratVec ℝ (I.v i).val ⬝ᵥ x = ratVec ℝ I.b.val i
  | true, I, x =>
    -- For a basis presentation the length of b reduces to the ambient dimension.
    let point : Fractions I.n := I.b
    x - ratVec ℝ point.val ∈ I.space

/-- The original relaxation in Corollary E.4 imposes the box on the given affine space
before integrality and the label equation. -/
def relaxation (x : Vec ℝ I.n) : Prop :=
  I.affine x ∧ GroupConstrainedIP.RealIntervals I.lower I.upper x

/-- The labelled integer feasible set in Corollary E.4. -/
def feasible (x : Vec ℤ I.n) : Prop :=
  I.relaxation (intVec ℝ x) ∧ evaluate I.L.γ x = I.L.r

/-- The restricted problem of Corollary E.4 intersects the original search with
the returned finite intervals. Inward rounding may leave an empty interval. -/
def restricted (lo hi x : Vec ℤ I.n) : Prop :=
  I.feasible x ∧ lo ≤ x ∧ x ≤ hi

/-- Corollary E.4 bounds every width, preserves feasibility and keeps at least one
minimizer of the working objective whenever the original problem is feasible. -/
def Preserves (D : ℕ) (c : Vec ℚ I.n) (lo hi : Vec ℤ I.n) : Prop :=
  (∀ j, hi j - lo j ≤ 2 * (I.n : ℤ) * I.L.m * D) ∧
  ((∃ x, I.restricted lo hi x) ↔ ∃ x, I.feasible x) ∧
  ((∃ x, I.feasible x) → ∃ x, I.restricted lo hi x ∧
    ∀ y, I.feasible y → evaluate c x ≤ evaluate c y)

end Presentation
end FiniteBox

namespace GroupConstrainedIP

open GroupSFM.Machine IP Polyhedra Circuits FiniteBox

/-- Corollary E.4 returns the preprocessing reply and both arrays of finite endpoints.
After an infeasibility report the arrays can be arbitrary intervals of the stated width. -/
def Preprocessed {basis : Bool} (I : Presentation basis) (D : ℕ) (out : Value) : Prop :=
  ∃ (a : LinearReply I.n) (lo hi : Vec ℤ I.n),
    out = .pair a.encode (.pair (.integerVector lo) (.integerVector hi)) ∧
    a.Correct I.relaxation I.c.val I.L.γ ∧ I.Preserves D (a.workingCost I.c.val) lo hi

/-- One execution in Corollary E.4. In the indexed case D is supplied in addition to
the presentation. The indexed program takes time polynomial in the dimensions and D,
hence polynomial in the dimensions whenever D is polynomially bounded. -/
def Restricts {basis : Bool} (G : Type) [AddCommGroup G] (indexed : Bool)
    (p : ICode) (d e D : ℕ) (I : Presentation basis) (C : ℕ) : Prop :=
  (I.L.G ≃+ G) →
  (basis = true → LinearIndependent ℝ (fun i ↦ ratVec ℝ (I.v i).val)) →
  (∃ x, I.affine x) → μ I.space ≤ D →
  let input := if indexed then Value.pair I.input (.idx D) else I.input
  Runs p d e (if indexed then I.size + D else I.size) input (Preprocessed I D) C


end GroupConstrainedIP
end GroupOptimization
end

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

def clearRows (v : Fin p → Fractions n) : Mat ℤ p n := Matrix.of fun i ↦ clearVec (v i)
def residual (A : Mat ℤ n p) : Mat ℤ n n :=
  weight A • (1 : Mat ℤ n n) - A * ((Aᵀ * A).adjugate * Aᵀ)

theorem annihilates (A : Mat ℤ n p) : residual A * A = 0 := by
  rw [residual,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    adjugate_mul,Matrix.mul_smul,Matrix.mul_one,weight,sub_self]

theorem kernel_span {A : Mat ℤ n p} (ha : MinorBounds.Full A) :
    kernel (residual A) = columns A := by
  have inj : Function.Injective (overQ A).mulVec :=
    Matrix.mulVec_injective_iff.mpr ((Distance.integer_independent ℚ A).mpr ha)
  have hn : weight A ≠ 0 := weight_ne fun z h ↦ inj (h.trans (overQ A).mulVec_zero.symm)
  have hn' : (weight A : ℝ) ≠ 0 := by exact_mod_cast hn
  have mul (B : Mat ℤ n n) (A : Mat ℤ n p) : realMat (B * A) = realMat B * realMat A := by
    ext;simp [realMat,Matrix.mul_apply]
  apply le_antisymm
  · intro z hz
    let T := (Aᵀ * A).adjugate * Aᵀ
    have e : realMat (residual A) = (weight A : ℝ) • (1 : Mat ℝ n n) - realMat A * realMat T := by
      ext i j
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
        realMat,residual,Matrix.mul_apply,T,Matrix.one_apply]
      split <;> simp
    change realMat (residual A) *ᵥ z = 0 at hz
    rw [e,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,sub_eq_zero] at hz
    refine ⟨(weight A : ℝ)⁻¹ • (realMat T *ᵥ z),?_⟩
    rw [mulVecLin_apply,mulVec_smul,← hz,inv_smul_smul₀ hn']
  rintro _ ⟨x,rfl⟩
  rw [kernel,LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,← mul,annihilates]
  simp [realMat]

theorem coerced (w : Fractions n) :
    intVec ℝ (clearVec w) = (factor w : ℝ) • toReal w.val := by
  ext j
  simpa [intVec,ratVec,toReal] using congrArg (fun z : ℚ ↦ (z : ℝ)) (congrFun (cleared w) j)

theorem pos (w : Fractions n) : 0 < (factor w : ℝ) := by exact_mod_cast positive w

theorem scaledRow (v : Fin p → Fractions n) (i : Fin p) :
    realMat (clearRows v) i = (factor (v i) : ℝ) • toReal (v i).val := coerced _

theorem basisFrame (v : Fin p → Fractions n) :
    columns (clearRows v)ᵀ = Submodule.span ℝ (Set.range fun i ↦ toReal (v i).val) := by
  rw [columns,range_mulVecLin]
  have e (i) : (realMat (clearRows v)ᵀ).col i = (factor (v i) : ℝ) • toReal (v i).val :=
    scaledRow v i
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,rfl⟩
  · rw [e];exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have h := Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := (realMat (clearRows v)ᵀ).col) i)
  rw [e] at h
  exact (Submodule.smul_mem_iff _ (pos _).ne').mp h

theorem basisFull (v : Fin p → Fractions n)
    (h : LinearIndependent ℝ (fun i ↦ toReal (v i).val)) : MinorBounds.Full (clearRows v)ᵀ := by
  have e : (realMat (clearRows v)ᵀ).col = fun i ↦ (factor (v i) : ℝ) • toReal (v i).val :=
    funext (scaledRow v)
  rw [MinorBounds.Full,e]
  exact h.units_smul (fun i ↦ Units.mk0 (factor (v i) : ℝ) (pos (v i)).ne')

end GroupOptimization.GroupConstrainedIP.Intervals
