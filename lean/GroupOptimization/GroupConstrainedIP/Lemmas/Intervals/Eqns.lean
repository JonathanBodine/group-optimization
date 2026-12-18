import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.Frame

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

variable {β : Bool}

def eqMatrix (v : Fin p → Fractions n) (b : Fractions p) := (factor b : ℤ) • clearRows v
def eqTarget (v : Fin p → Fractions n) (b : Fractions p) : Vec ℤ p :=
  fun i ↦ (factor (v i) : ℤ) * clearVec b i

def pointMatrix (v : Fin p → Fractions n) (b : Fractions n) :=
  (factor b : ℤ) • residual (clearRows v)ᵀ
def pointTarget (v : Fin p → Fractions n) (b : Fractions n) :=
  residual (clearRows v)ᵀ *ᵥ clearVec b

theorem scaleMatrix (A : Mat ℤ p n) (d : ℕ) :
    realMat ((d : ℤ) • A) = (d : ℝ) • realMat A := by
  ext i j; simp [realMat]

theorem viaRows (I : Presentation false) (x : Vec ℝ I.n) :
    I.affine x ↔ realMat (eqMatrix I.v I.b) *ᵥ x = intVec ℝ (eqTarget I.v I.b) := by
  rw [eqMatrix,scaleMatrix,smul_mulVec,funext_iff]
  apply forall_congr'
  intro i
  have e : ((clearVec I.b i : ℤ) : ℝ) = (factor I.b : ℝ) * toReal I.b.val i :=
    congrFun (coerced I.b) i
  change toReal (I.v i).val ⬝ᵥ x = toReal I.b.val i ↔
    (factor I.b : ℝ) * (realMat (clearRows I.v) i ⬝ᵥ x) = ((eqTarget I.v I.b i : ℤ) : ℝ)
  rw [scaledRow,smul_dotProduct,smul_eq_mul,eqTarget,Int.cast_mul,Int.cast_natCast,e,mul_left_comm]
  exact ⟨fun h ↦ by rw [h],fun h ↦
    mul_left_cancel₀ (pos I.b).ne' (mul_left_cancel₀ (pos (I.v i)).ne' h)⟩
def Independent (I : Presentation β) :=
  β = true → LinearIndependent ℝ (fun i ↦ ratVec ℝ (I.v i).val)

theorem viaPoint (I : Presentation true) (hi : Independent I) (x : Vec ℝ I.n) :
    I.affine x ↔ realMat (pointMatrix I.v I.b) *ᵥ x = intVec ℝ (pointTarget I.v I.b) := by
  let b : Fractions I.n := I.b
  let R := residual (clearRows I.v)ᵀ
  have e : intVec ℝ (pointTarget I.v b) = realMat R *ᵥ intVec ℝ (clearVec b) :=
    MinorBounds.realVec_mulVec R (clearVec b)
  change x - toReal b.val ∈ Submodule.span ℝ (Set.range fun i ↦ toReal (I.v i).val) ↔
    realMat (pointMatrix I.v b) *ᵥ x = intVec ℝ (pointTarget I.v b)
  rw [← basisFrame,← kernel_span (basisFull I.v (hi rfl)),kernel,LinearMap.mem_ker,mulVecLin_apply,
    mulVec_sub,sub_eq_zero,e,coerced,pointMatrix,scaleMatrix,mulVec_smul,smul_mulVec,
    smul_right_inj (pos _).ne']

theorem rational (I : Presentation β) : RationalSpace I.space := by
  cases β
  · have e : I.space = kernel (clearRows I.v) := by
      ext x
      rw [kernel,LinearMap.mem_ker,mulVecLin_apply]
      change (Matrix.of fun i ↦ toReal (I.v i).val) *ᵥ x = 0 ↔ _
      rw [funext_iff,funext_iff]
      apply forall_congr'
      intro i
      change _ ↔ realMat (clearRows I.v) i ⬝ᵥ x = 0
      rw [scaledRow,smul_dotProduct,smul_eq_mul,mul_eq_zero,or_iff_right (pos (I.v i)).ne']
      rfl
    obtain ⟨r,A,_,h⟩ := MinorBounds.frame (Decomposition.of_kernel (clearRows I.v))
    exact ⟨r,A,e.trans h.symm⟩
  exact ⟨_,(clearRows I.v)ᵀ,(basisFrame I.v).symm⟩

theorem member (I : Presentation β) {x : Vec ℝ I.n} (hx : I.affine x) (y : Vec ℝ I.n) :
    I.affine y ↔ y - x ∈ I.space := by
  cases β
  · change (∀ i, toReal (I.v i).val ⬝ᵥ y = toReal I.b.val i) ↔
      (Matrix.of fun i ↦ toReal (I.v i).val) *ᵥ (y - x) = 0
    rw [funext_iff]
    apply forall_congr'
    intro i
    change _ ↔ toReal (I.v i).val ⬝ᵥ (y-x) = 0
    rw [dotProduct_sub,sub_eq_zero,show toReal (I.v i).val ⬝ᵥ x = _ from hx i]
  let b : Fractions I.n := I.b
  change x - toReal b.val ∈ I.space at hx
  change y - toReal b.val ∈ I.space ↔ _
  rw [← I.space.sub_mem_iff_left hx,sub_sub_sub_cancel_right]

end GroupOptimization.GroupConstrainedIP.Intervals
