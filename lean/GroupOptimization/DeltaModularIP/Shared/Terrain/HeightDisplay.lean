import GroupOptimization.Circuits.Duality
import GroupOptimization.DeltaModularIP.Shared.Gain.ConeWidth
import GroupOptimization.DeltaModularIP.Shared.Terminals.PanelChart
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Pi

/-! # Coordinatewise integer rounding in a real kernel -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Matrix

def IntegralBox {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) : Prop :=
  ∀ (x : Fin N → ℝ), realMatrix T *ᵥ x = 0 →
    ∃ y : Fin N → ℤ, T *ᵥ y = 0 ∧ ∀ i, ⌊x i⌋ ≤ y i ∧ y i ≤ ⌈x i⌉

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Box integrality characterizes cap one

On any nonsingular coordinate minor of a lattice basis of the kernel,
the rational kernel realizes the unit vectors. Rounding fixes those
coordinates, so the same minor has an integral left inverse.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Matrix Module Gain Cap Saturation Intersection
open Binary (dual)

variable {N h r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem lift (box : IntegralBox T)
    (b : Basis (Fin r) ℤ (integralPoints (dual (rowSpace T))))
    (I : Fin r → Fin N) (nz : magnitude (rows b) I ≠ 0) (i : Fin r) :
    ∃ y : integralPoints (dual (rowSpace T)), ∀ j,
      y.val (I j) = (1 : Matrix (Fin r) (Fin r) ℤ) i j := by
  let M := (rows b).map (Int.castRingHom ℚ)
  let P := M.submatrix id I
  have hp : IsUnit P.det := by
    have cast : (((rows b).submatrix id I).det : ℚ) = P.det := by
      rw [Int.cast_det]
      rfl
    rw [isUnit_iff_ne_zero,← cast]
    exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp nz)
  let A := P⁻¹ * M
  have pivot : A.submatrix id I = 1 := by
    rw [show A = P⁻¹ * M from rfl,submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id]
    exact nonsing_inv_mul P hp
  have mem : A.row i ∈ dual (rowSpace T) := by
    rw [← (presents_rows b).2,rowSpace_eq_range]
    exact ⟨P⁻¹ i,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
  obtain ⟨y,hy,bounds⟩ := box _ (PotentialRegular.mem_kernel.mp mem)
  have inside : y ∈ integralPoints (dual (rowSpace T)) := by
    rw [mem_integralPoints,dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
    funext j
    refine ((Int.castRingHom ℚ).map_mulVec T y j).symm.trans ?_
    simp [hy]
  refine ⟨⟨y,inside⟩,fun j ↦ ?_⟩
  have point : PotentialRegular.embed (A.row i) (I j) =
      ((1 : Matrix (Fin r) (Fin r) ℤ) i j : ℝ) := by
    change (A.submatrix id I i j : ℝ) = _
    rw [pivot]
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  have bound := bounds (I j)
  rw [point,Int.floor_intCast,Int.ceil_intCast] at bound
  exact le_antisymm bound.2 bound.1

private theorem minor (box : IntegralBox T)
    (b : Basis (Fin r) ℤ (integralPoints (dual (rowSpace T))))
    (I : Fin r → Fin N) : magnitude (rows b) I ≤ 1 := by
  by_cases nz : magnitude (rows b) I = 0
  · exact nz.trans_le (Nat.zero_le _)
  choose y hy using lift box b I nz
  let C := Matrix.of fun i j ↦ b.repr (y i) j
  have eq : C * (rows b).submatrix id I = 1 := by
    ext i j
    rw [← hy i j]
    have he := congrArg (integralPoints (dual (rowSpace T))).subtype (b.sum_repr (y i))
    rw [map_sum] at he
    simpa [Matrix.mul_apply,C,rows,Finset.sum_apply] using congrFun he (I j)
  have det := congrArg Matrix.det eq
  rw [det_mul,det_one] at det
  have unit : IsUnit ((rows b).submatrix id I).det :=
    ⟨⟨_,C.det,(mul_comm _ _).trans det,det⟩,rfl⟩
  exact (Int.natAbs_of_isUnit unit).le

private theorem regular (box : IntegralBox T) : Fits TUFamily T := by
  let b := finBasis ℤ (integralPoints (dual (rowSpace T)))
  change rho (rowSpace T) ≤ 1
  rw [← rho_dual,rho_le_iff,(presents_rows b).atMost_iff]
  exact fun I ↦ (Nat.div_le_self _ _).trans (minor box b I)

private theorem round (fit : Fits TUFamily T) : IntegralBox T := by
  obtain ⟨_,U,_,pres,tu,_⟩ := exists_tu_presentation_of_atMost_one
    (L := rowSpace T) (rho_le_iff.mp fit)
  intro x hx
  obtain ⟨y,hy,err⟩ := round_kernel tu pres.1 x (real_kernel_mono pres.2.le hx)
  refine ⟨y,int_combined_kernel_mono (pres.2.ge.trans le_sup_left) hy hy,fun i ↦ ?_⟩
  have h := abs_lt.mp (err i)
  constructor
  · apply Int.lt_add_one_iff.mp
    exact_mod_cast (show (⌊x i⌋ : ℝ) < y i + 1 by linarith [Int.floor_le (x i)])
  apply Int.lt_add_one_iff.mp
  exact_mod_cast (show (y i : ℝ) < ⌈x i⌉ + 1 by linarith [Int.le_ceil (x i)])

theorem integralKernel :
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), IntegralBox T ↔ Fits TUFamily T := fun _ ↦ ⟨regular,round⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Making a kernel regular on the support of a small lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

/-- The local coordinates of any ambient kernel vector belong to the
factor. They can also be replaced by any vector of the factor. -/
structure Component (T : Matrix (Fin h) (Fin N) ℤ) (U : Matrix (Fin k) (Fin n) ℤ)
    (e : Fin n → Fin N) : Prop where
  inj : Injective e
  project : ∀ x, realMatrix T *ᵥ x = 0 → realMatrix U *ᵥ (x ∘ e) = 0
  replace : ∀ x y, realMatrix T *ᵥ x = 0 → realMatrix U *ᵥ (y ∘ e) = 0 →
    (∀ j, j ∉ Set.range e → y j = x j) → realMatrix T *ᵥ y = 0

def Within (x y : Fin n → ℝ) : Prop := ∀ i, y i = 0 → x i = 0

def Roundable (U : Matrix (Fin k) (Fin n) ℤ) (y : Fin n → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ), Within x y → realMatrix U *ᵥ x = 0 →
    ∃ z : Fin n → ℤ, U *ᵥ z = 0 ∧ ∀ i, ⌊x i⌋ ≤ z i ∧ z i ≤ ⌈x i⌉

def Load (x : Fin N → ℝ) (δ : ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ δ

def Leveled (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (p : Fin r → ℤ) (δ : ℝ) (x : Fin N → ℝ) :=
  Load x δ ∧ realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = realGain p

/-- The gain rows can couple different factors. We preserve their
total value and shrink the support, with a uniform change of scale. -/
def Flexible (P : Gain.Family) (a d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {N n h k r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
      (U : Matrix (Fin k) (Fin n) ℤ) (e : Fin n → Fin N),
      r ≤ a → Gain.Frame T W d → Component T U e → Fits P U →
      ∀ (p : Fin r → ℤ) (x : Fin N → ℝ), Leveled T W p δ x →
        ∃ y, Leveled T W p ε y ∧ Within y x ∧ Roundable U (y ∘ e)

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Choosing a local modification that preserves all the gains -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

def Interior (F : Finset (Fin N)) (δ : ℝ) (x : Fin N → ℝ) :=
  On F x ∧ ∀ i ∈ F, δ ≤ x i ∧ x i ≤ 1

def Modify (T : Matrix (Fin h) (Fin N) ℤ) (F S A : Finset (Fin N)) (δ H : ℝ) :=
  S ⊆ F ∧ ∀ x, Interior F δ x → realMatrix T *ᵥ x = 0 →
    ∃ y, On S y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧ ∀ i ∉ A, y i = x i

def Overlap {t : ℕ} (A : Fin t → Finset (Fin N)) (b : ℕ) :=
  ∀ i, (univ.filter fun j ↦ i ∈ A j).card ≤ b

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Total error under a bounded linear functional

Choose each sign to make its contribution nonnegative. Overlap bounds
the absolute value of the signed sum in every coordinate. Adding one
to that bound gives a positive scale even when the overlap vanishes.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Matrix Finset Gain

theorem smallError :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ {N h t b : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (F : Finset (Fin N)) (A : Fin t → Finset (Fin N)) (H : ℝ),
      0 ≤ H → Overlap A b →
      ∀ e : Fin t → Fin N → ℝ,
        (∀ i, On F (e i) ∧ On (A i) (e i) ∧ realMatrix T *ᵥ e i = 0 ∧ ∀ j, |e i j| ≤ H) →
        ∀ f : (Fin N → ℝ) →ₗ[ℝ] ℝ,
          (∀ x, On F x → realMatrix T *ᵥ x = 0 → (∀ i, |x i| ≤ 1) → f x ≤ 1) →
          ∑ i, |f (e i)| ≤ 1 + (b : ℝ)*H := by
  intro N h t b T F A H nonneg overlap e data f bound
  let s := fun i ↦ if 0 ≤ f (e i) then (1 : ℝ) else -1
  let w := ∑ i, s i • e i
  have value : f w = ∑ i, |f (e i)| := by
    unfold w
    rw [map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 ≤ f (e i)
    · simp [s,hi,abs_of_nonneg hi]
    simp [s,hi,abs_of_neg (lt_of_not_ge hi)]
  have supp : On F w := by
    intro j hj
    unfold w
    rw [Finset.sum_apply]
    exact sum_eq_zero fun i _ ↦ by simp [(data i).1 j hj]
  have ker : realMatrix T *ᵥ w = 0 := by
    unfold w
    rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ by rw [mulVec_smul,(data i).2.2.1,smul_zero]
  have size (j) : |w j| ≤ (b : ℝ) * H := by
    unfold w
    rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ i, if j ∈ A i then H else 0) ?_ ?_)
    · refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : j ∈ A i
      · have unit : |s i| = 1 := by unfold s; split <;> simp
        rw [ite_eq_left hi,Pi.smul_apply,smul_eq_mul,abs_mul,unit,one_mul]
        exact (data i).2.2.2 j
      simp [hi,(data i).2.1 j hi]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap j) nonneg
  let c := 1 + (b : ℝ) * H
  have pos : 0 < c := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) nonneg)
  have test := bound (c⁻¹ • w) (fun i hi ↦ by simp [supp i hi])
    (by rw [mulVec_smul,ker,smul_zero]) (fun i ↦ by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
      exact (size i).trans (le_add_of_nonneg_left zero_le_one))
  rwa [map_smul,smul_eq_mul,value,inv_mul_le_iff₀ pos,mul_one] at test

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Passing from bounded packings to small lifts, factor by factor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

def Pass (P Q : Gain.Family) (c : ℕ) : Prop :=
  ∃ K : ℕ, ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    T *ᵥ (1 : Fin N → ℤ) = 0 → PackLimit T univ c →
    ∃ Z : Finset (Fin N), Z.card ≤ K ∧ Fits Q (restrictCols (univ \ Z) T)

/-- The target can depend on the number of parts in the signed union.
It is reached before the signs of the parts are chosen. -/
structure Admits (P : Gain.Family) : Prop where
  copies : CopyClosed P
  restrict : RestrictClosed P
  transfer : ∀ c : ℕ, ∃ Q : Gain.Family, SignedClosed Q ∧ Pass P Q c ∧
    ∀ a d : ℕ, 0 < d → Flexible Q a d

def either (P Q : Gain.Family) : Gain.Family := fun n X ↦ P n X ∨ Q n X

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # A uniform margin on the support of a scaled gain lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Matrix

def margin (d : ℕ) : ℝ := 1 / (4 * (d.factorial : ℝ))

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Half of a dilated box vertex on the original support

Choose a single integer multiplier for all inputs at a given tolerance.
Apply the integral box bound to the stacked equations, keeping every
coordinate that was initially zero pinned throughout.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Matrix Finset
open scoped Classical

theorem margin_pos (d : ℕ) : 0 < margin d := by
  have pos : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  unfold margin
  positivity

theorem margin_le (d : ℕ) : margin d ≤ 1/4 := by
  have one : 1 ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  exact one_div_le_one_div_of_le (by norm_num) (show (4 : ℝ) ≤ 4*d.factorial by linarith)

theorem gainInterior :
    ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
        Gain.Frame T W d → ∀ p x, Leveled T W p δ x →
          ∃ (m : ℝ) (z : Fin N → ℝ), 0 < m ∧ 1 ≤ ε*m ∧ Within z x ∧
            (∀ i, z i = 0 ∨ (2*margin d ≤ z i ∧ z i ≤ 1/2)) ∧
            realMatrix T *ᵥ z = 0 ∧ realMatrix W *ᵥ z = m • realGain p := by
  intro d ε pos
  obtain ⟨m,big⟩ := exists_nat_gt (1 / ε)
  have hm : 0 < (m : ℝ) := lt_trans (by positivity) big
  have scale : 1 ≤ ε*m := by rw [mul_comm]; exact (div_le_iff₀ pos).mp big.le
  refine ⟨1 / (2 * (m : ℝ)),by positivity,?_⟩
  rintro N h r T W frame p x ⟨box,ht,hw⟩
  let F := univ.filter fun i ↦ x i ≠ 0
  have supp : On F x := fun i hi ↦ by simpa [F] using hi
  have gain : realMatrix W *ᵥ x = ((1 : ℕ) : ℝ) • realGain p := by simpa using hw
  obtain ⟨S,z,sub,onS,bounds,eq⟩ := interior_of_box basicBox frame.joint F x _
    supp (show 0 < m by exact_mod_cast hm) box (stacked_reading ht gain)
  refine ⟨m,z,hm,scale,?_,?_,?_⟩
  · intro i hi
    exact onS i fun mem ↦ (mem_filter.mp (sub mem)).2 hi
  · intro i
    by_cases hi : i ∈ S
    · right
      rw [show 2 * margin d = 1 / (2 * (d.factorial : ℝ)) by unfold margin; ring]
      exact bounds i hi
    exact .inl (onS i hi)
  apply split_reading
  rw [eq]
  funext i
  cases i <;> simp

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Recursive elimination of local obstructions to integral rounding -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}
variable {t b c q : ℕ}

def positions (e : Fin n → Fin N) (F : Finset (Fin N)) :=
  univ.filter fun i ↦ e i ∈ F

def Options (U : Matrix (Fin k) (Fin n) ℤ) (F : Finset (Fin n))
    (t b : ℕ) (δ H : ℝ) : Prop :=
  ∃ S A : Fin t → Finset (Fin n), Overlap A b ∧
    (∀ i, Modify U F (S i) (A i) δ H) ∧
    ∀ i y, On (S i) y → Roundable U y

/-- After any further pins there are many locally supported corrections,
or a bounded number of pins permits one fewer exceptional step. -/
def Scheme (U : Matrix (Fin k) (Fin n) ℤ) (t b c : ℕ) (δ H : ℝ) :
    ℕ → Finset (Fin n) → Prop
  | 0, F => ∀ S ⊆ F, Options U S t b δ H
  | q+1, F => ∀ S ⊆ F, Options U S t b δ H ∨
    ∃ Z : Finset (Fin n), Z.card ≤ c ∧ Scheme U t b c δ H q (S \ Z)

def HasScheme (P : Gain.Family) (q d : ℕ) :=
  ∃ (H : ℝ) (b : ℕ), 1 ≤ H ∧ ∀ t, ∃ c : ℕ,
    ∀ {n k : ℕ} (U : Matrix (Fin k) (Fin n) ℤ), Fits P U →
      Scheme U t b c (margin d) H q univ

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Extending local modifications to the ambient equations

Retain all coordinates outside the component. Only images of the local
change sets count toward overlap, since no other coordinates change.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Function Gain
open scoped Classical

variable {N n t b : ℕ} {e : Fin n → Fin N}

private theorem image_overlap {A : Fin t → Finset (Fin n)}
    (inj : Injective e) (bound : Overlap A b) :
    Overlap (fun j ↦ (A j).image e) b := by
  intro v
  by_cases mem : v ∈ Set.range e
  · obtain ⟨i,rfl⟩ := mem
    simpa only [mem_image,inj.eq_iff,exists_eq_right] using bound i
  have none (j) : v ∉ (A j).image e := fun h ↦
    mem (let ⟨i,_,hi⟩ := mem_image.mp h; ⟨i,hi⟩)
  simp [none]

theorem globalOptions :
    open Matrix Module in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {N n h k t b : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (U : Matrix (Fin k) (Fin n) ℤ) (e : Fin n → Fin N)
      (F : Finset (Fin N)) (δ H : ℝ),
      Component T U e → 0 < δ → 1 ≤ H → Options U (positions e F) t b δ H →
      ∃ S A : Fin t → Finset (Fin N), Overlap A b ∧
        (∀ i, Modify T F (S i) (A i) δ H) ∧
        ∀ i y, On (S i) y → Roundable U (y ∘ e) := by
  rintro N n h k t b T U e F δ H comp pos large ⟨S,A,bound,mods,round⟩
  let rest := F.filter fun v ↦ v ∉ Set.range e
  refine ⟨fun i ↦ rest ∪ (S i).image e,fun i ↦ (A i).image e,
    image_overlap comp.inj bound,fun i ↦ ?_,?_⟩
  · obtain ⟨sub,modify⟩ := mods i
    constructor
    · refine union_subset (filter_subset _ _) ?_
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp (sub hj)).2
    intro x interior ker
    have localBox : Interior (positions e F) δ (x ∘ e) := by
      refine ⟨fun j hj ↦ interior.1 _ (fun mem ↦ hj (mem_filter.mpr ⟨mem_univ _,mem⟩)),?_⟩
      exact fun j hj ↦ interior.2 _ (mem_filter.mp hj).2
    obtain ⟨z,supp,load,hz,fix⟩ := modify _ localBox (comp.project _ ker)
    let y := Function.extend e z x
    have here (j) : y (e j) = z j := comp.inj.extend_apply z x j
    have away (v) (hv : v ∉ Set.range e) : y v = x v := extend_apply' _ _ _ hv
    refine ⟨y,?_,?_,comp.replace x y ker (by rw [show y ∘ e = z from funext here]; exact hz)
      away,?_⟩
    · intro v hv
      by_cases mem : v ∈ Set.range e
      · obtain ⟨j,rfl⟩ := mem
        exact (here j).trans (supp j fun hj ↦ hv (mem_union_right _ (mem_image_of_mem e hj)))
      exact (away v mem).trans (interior.1 _ fun h ↦
        hv (mem_union_left _ (mem_filter.mpr ⟨h,mem⟩)))
    · intro v
      by_cases mem : v ∈ Set.range e
      · obtain ⟨j,rfl⟩ := mem
        rw [here]
        exact load j
      rw [away v mem]
      by_cases hv : v ∈ F
      · exact ⟨pos.le.trans (interior.2 v hv).1,(interior.2 v hv).2.trans large⟩
      rw [interior.1 v hv]
      exact ⟨le_rfl,zero_le_one.trans large⟩
    intro v hv
    by_cases mem : v ∈ Set.range e
    · obtain ⟨j,rfl⟩ := mem
      exact (here j).trans (fix j fun hj ↦ hv (mem_image_of_mem e hj))
    exact away v mem
  intro i y hy
  apply round i
  intro j hj
  apply hy
  intro hit
  rcases mem_union.mp hit with old|new
  · exact (mem_filter.mp old).2 ⟨j,rfl⟩
  obtain ⟨l,hl,eq⟩ := mem_image.mp new
  exact hj (comp.inj eq ▸ hl)

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # A modular splitting criterion for bounded trees of factors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

open DisplayTree Terminals Binary

def tree (P : Gain.Family) : ℕ → Gain.Family
  | 0 => P
  | h+1 => either P (Flow.Parallel (tree P h) (tree P h))

def DualCase : Prop :=
  ∀ q, ∃ P : Gain.Family, Admits P ∧
    ∀ {n : ℕ} (F : Terminals.Frame n), F.Valid q → P n (dual F.space)

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Attainable totals of signed coordinates in a box -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Matrix

variable {n m : ℕ} {K : Type} [CommRing K]

def totals (π : Fin n → Fin m) (s : Fin n → ℤ) (x : Fin n → K) (j : Fin m) :=
  ∑ i, if π i = j then (s i : K) * x i else 0

def loSum [LinearOrder K] (π : Fin n → Fin m) (s : Fin n → ℤ)
    (l u : Fin n → K) (j : Fin m) :=
  ∑ i, if π i = j then min ((s i : K) * l i) ((s i : K) * u i) else 0

def hiSum [LinearOrder K] (π : Fin n → Fin m) (s : Fin n → ℤ)
    (l u : Fin n → K) (j : Fin m) :=
  ∑ i, if π i = j then max ((s i : K) * l i) ((s i : K) * u i) else 0

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Signed interval sums over an ordered ring

Each fiber can be filled independently. Set one coordinate to the
least value that leaves enough capacity in the remaining coordinates.
Only subtraction and comparison are needed, so integer totals admit
integer preimages by the same argument as real totals.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Gain Matrix

variable {n m : ℕ} {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem fill (l u : Fin n → K) (ord : ∀ i, l i ≤ u i)
    (S : Finset (Fin n)) (y : K) (lo : ∑ i ∈ S, l i ≤ y) (hi : y ≤ ∑ i ∈ S, u i) :
    ∃ x : Fin n → K, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ ∑ i ∈ S, x i = y := by
  induction S using Finset.induction_on generalizing y with
  | empty =>
    simp only [sum_empty] at lo hi
    exact ⟨l,fun i ↦ ⟨le_rfl,ord i⟩,sum_empty.trans (le_antisymm lo hi)⟩
  | @insert i S fresh ih =>
    rw [sum_insert fresh] at lo hi
    let a := max (l i) (y - ∑ j ∈ S, u j)
    have upper : a ≤ u i := max_le (ord i) (sub_le_iff_le_add.mpr hi)
    have small : a ≤ y - ∑ j ∈ S, l j :=
      max_le (le_sub_iff_add_le.mpr lo) (sub_le_sub_left (sum_le_sum fun j _ ↦ ord j) _)
    have large : y - ∑ j ∈ S, u j ≤ a := le_max_right _ _
    obtain ⟨x,hx,sum⟩ := ih (y-a) (le_sub_iff_add_le'.mpr (le_sub_iff_add_le.mp small))
      (sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp large))
    refine ⟨fun j ↦ if j = i then a else x j,fun j ↦ ?_,?_⟩
    · by_cases h : j = i
      · subst j
        simpa using (show l i ≤ a ∧ a ≤ u i from ⟨le_max_left _ _,upper⟩)
      simpa [h] using hx j
    rw [sum_insert fresh,ite_eq_left rfl]
    have same : (∑ j ∈ S, if j = i then a else x j) = ∑ j ∈ S, x j :=
      sum_congr rfl fun j hj ↦ ite_eq_right (show j ≠ i from fun h ↦ fresh (h ▸ hj))
    rw [same,sum,add_sub_cancel]

private theorem bounds {s : ℤ} (hs : |s| = 1) {l u x : K} (ord : l ≤ u) :
    min ((s : K)*l) ((s : K)*u) ≤ (s : K)*x ∧
      (s : K)*x ≤ max ((s : K)*l) ((s : K)*u) ↔ l ≤ x ∧ x ≤ u := by
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl
  · simp [min_eq_left ord,max_eq_right ord]
  simp [min_eq_right (neg_le_neg ord),max_eq_left (neg_le_neg ord),and_comm]

theorem signedIntervals :
    ∀ {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
      {n m : ℕ} (π : Fin n → Fin m) (s : Fin n → ℤ) (l u : Fin n → K),
      (∀ i, |s i| = 1) → (∀ i, l i ≤ u i) → ∀ y : Fin m → K,
        (∀ j, loSum π s l u j ≤ y j ∧ y j ≤ hiSum π s l u j) ↔
          ∃ x, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ totals π s x = y := by
  intro K _ _ _ n m π s l u hs ord y
  let L := fun i ↦ min ((s i : K)*l i) ((s i : K)*u i)
  let U := fun i ↦ max ((s i : K)*l i) ((s i : K)*u i)
  let F := fun j ↦ univ.filter fun i ↦ π i = j
  simp only [loSum,hiSum,← sum_filter]
  constructor
  · intro hy
    choose w hw total using fun j ↦ fill L U (fun _ ↦ min_le_max) (F j) (y j) (hy j).1 (hy j).2
    let x := fun i ↦ (s i : K) * w (π i) i
    have eq (i) : (s i : K) * x i = w (π i) i := by
      rcases (abs_eq zero_le_one).mp (hs i) with h | h <;> simp [x,h]
    refine ⟨x,fun i ↦ (bounds (hs i) (ord i)).mp ?_,?_⟩
    · rw [eq]
      exact hw (π i) i
    funext j
    rw [totals,← sum_filter]
    change ∑ i ∈ F j, (s i : K) * x i = y j
    rw [← total j]
    exact sum_congr rfl fun i hi ↦ by rw [eq,(mem_filter.mp hi).2]
  rintro ⟨x,hx,rfl⟩ j
  rw [totals,← sum_filter]
  have h (i) := (bounds (hs i) (ord i)).mpr (hx i)
  exact ⟨sum_le_sum fun i _ ↦ (h i).1,sum_le_sum fun i _ ↦ (h i).2⟩

variable (π : Fin n → Fin m) (s l u : Fin n → ℤ)

@[simp] theorem totals_cast (x : Fin n → ℤ) (j : Fin m) :
    ((totals π s x j : ℤ) : ℝ) = totals π s (realGain x) j := by
  simp [totals,realGain,Int.cast_ite]

@[simp] theorem loSum_cast (j : Fin m) :
    ((loSum π s l u j : ℤ) : ℝ) = loSum π s (realGain l) (realGain u) j := by
  simp [loSum,realGain,Int.cast_ite,Int.cast_min]

@[simp] theorem hiSum_cast (j : Fin m) :
    ((hiSum π s l u j : ℤ) : ℝ) = hiSum π s (realGain l) (realGain u) j := by
  simp [hiSum,realGain,Int.cast_ite,Int.cast_max]

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # A separating functional with a prescribed maximum

The nonnegative box contains zero, so the separated gain has strictly
positive value. The symmetric box contains the given preimage of that
gain. Its maximum is therefore positive and can be scaled to one.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Matrix Gain

variable {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)) (a b : ℝ)

private def box : Set (Fin N → ℝ) :=
  Set.Icc (fun _ ↦ a) (fun _ ↦ b) ∩
    {x | On F x} ∩ {x | realMatrix T *ᵥ x = 0}

private theorem continuousRead : Continuous (fun x ↦ realMatrix T *ᵥ x) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : Fin N → ℝ ↦ ∑ j, realMatrix T i j * x j)
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

private theorem compactBox : IsCompact (box T F a b) := by
  have closed : IsClosed {x : Fin N → ℝ | On F x} := by
    simp only [On,Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const
  exact (isCompact_Icc.inter_right closed).inter_right
    (isClosed_eq (continuousRead T) continuous_const)

private theorem convexBox : Convex ℝ (box T F a b) := by
  rintro x ⟨⟨bx,sx⟩,hx⟩ y ⟨⟨by',sy⟩,hy⟩ u v hu hv sum
  refine ⟨⟨convex_Icc _ _ bx by' hu hv sum,fun i hi ↦ ?_⟩,?_⟩
  · simp [sx i hi,sy i hi]
  change realMatrix T *ᵥ (u • x + v • y) = 0
  rw [mulVec_add,mulVec_smul,mulVec_smul,hx,hy,smul_zero,smul_zero,zero_add]

private theorem symmetric {x : Fin N → ℝ} :
    x ∈ box T F (-1) 1 ↔ On F x ∧ realMatrix T *ᵥ x = 0 ∧ (∀ i, |x i| ≤ 1) := by
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,supp⟩,ker⟩
    exact ⟨supp,ker,fun i ↦ abs_le.mpr ⟨lo i,hi i⟩⟩
  rintro ⟨supp,ker,bounds⟩
  exact ⟨⟨⟨fun i ↦ (abs_le.mp (bounds i)).1,fun i ↦ (abs_le.mp (bounds i)).2⟩,supp⟩,ker⟩

private theorem positiveBox {x : Fin N → ℝ} :
    x ∈ box T F 0 b ↔ On F x ∧ Load x b ∧ realMatrix T *ᵥ x = 0 := by
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,supp⟩,ker⟩
    exact ⟨supp,fun i ↦ ⟨lo i,hi i⟩,ker⟩
  rintro ⟨supp,bounds,ker⟩
  exact ⟨⟨⟨fun i ↦ (bounds i).1,fun i ↦ (bounds i).2⟩,supp⟩,ker⟩

theorem gainSeparation :
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
      (F S : Finset (Fin N)) (H : ℝ), 0 ≤ H →
      ∀ z : Fin N → ℝ, On F z → realMatrix T *ᵥ z = 0 → (∀ i, |z i| ≤ 1) →
      (¬∃ y : Fin N → ℝ, On S y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧
        realMatrix W *ᵥ y = realMatrix W *ᵥ z) →
      ∃ (f : (Fin r → ℝ) →ₗ[ℝ] ℝ) (v : Fin N → ℝ),
        (On F v ∧ realMatrix T *ᵥ v = 0 ∧ (∀ i, |v i| ≤ 1)) ∧
        f (realMatrix W *ᵥ v) = 1 ∧
        (∀ x : Fin N → ℝ, On F x → realMatrix T *ᵥ x = 0 → (∀ i, |x i| ≤ 1) →
          f (realMatrix W *ᵥ x) ≤ 1) ∧
        (∀ y : Fin N → ℝ, On S y → Load y H → realMatrix T *ᵥ y = 0 →
          f (realMatrix W *ᵥ y) < f (realMatrix W *ᵥ z)) := by
  intro N h r T W F S H nonneg z sz tz bz bad
  let g := (realMatrix W).mulVecLin
  have miss : g z ∉ g '' (box T S 0 H) := by
    rintro ⟨y,hy,eq⟩
    obtain ⟨sy,by',ty⟩ := (positiveBox T S H).mp hy
    exact bad ⟨y,sy,by',ty,eq⟩
  have cont : Continuous g := continuousRead W
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    ((convexBox T S 0 H).linear_image g) ((compactBox T S 0 H).image cont).isClosed miss
  have zero : 0 ∈ box T S 0 H :=
    (positiveBox T S H).mpr ⟨fun _ _ ↦ rfl,fun _ ↦ ⟨le_rfl,nonneg⟩,mulVec_zero _⟩
  have pos : 0 < f (g z) := by
    simpa using (below (g 0) ⟨0,zero,rfl⟩).trans above
  have mem := (symmetric T F).mpr ⟨sz,tz,bz⟩
  obtain ⟨v,hv,best⟩ := (compactBox T F (-1) 1).exists_isMaxOn ⟨z,mem⟩
    (f.continuous.comp cont).continuousOn
  have top : 0 < f (g v) := pos.trans_le (best mem)
  refine ⟨(f (g v))⁻¹ • f.toLinearMap,v,(symmetric T F).mp hv,?_,?_,?_⟩
  · exact inv_mul_cancel₀ top.ne'
  · intro x sx tx bx
    change (f (g v))⁻¹ * f (g x) ≤ 1
    rw [inv_mul_le_iff₀ top,mul_one]
    exact best ((symmetric T F).mpr ⟨sx,tx,bx⟩)
  intro y sy by' ty
  have hy := (positiveBox T S H).mpr ⟨sy,by',ty⟩
  exact mul_lt_mul_of_pos_left ((below (g y) ⟨y,hy,rfl⟩).trans above) (inv_pos.mpr top)

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # A separated gain detects the change in a perturbed lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

theorem forceOne (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    {F S A : Finset (Fin N)} {δ H : ℝ} (pos : 0 < δ) (small : δ ≤ 1/2)
    (large : 1 ≤ H) (fix : Modify T F S A δ H)
    {z : Fin N → ℝ} (onF : On F z) (box : ∀ i ∈ F, 2*δ ≤ z i ∧ z i ≤ 1/2)
    (ker : realMatrix T *ᵥ z = 0)
    (fail : ¬∃ y, On S y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧
      realMatrix W *ᵥ y = realMatrix W *ᵥ z) :
    ∃ (f : (Fin r → ℝ) →ₗ[ℝ] ℝ) (e : Fin N → ℝ),
      (On F e ∧ On A e ∧ realMatrix T *ᵥ e = 0 ∧ ∀ i, |e i| ≤ H) ∧
      (∀ x, On F x → realMatrix T *ᵥ x = 0 → (∀ i, |x i| ≤ 1) →
        f (realMatrix W *ᵥ x) ≤ 1) ∧ δ < f (realMatrix W *ᵥ e) := by
  have norm (i) : |z i| ≤ 1 := by
    by_cases hi : i ∈ F
    · rw [abs_le]
      constructor <;> linarith [(box i hi).1,(box i hi).2]
    simp [onF i hi]
  obtain ⟨f,v,⟨sv,kv,bv⟩,gain,bound,sep⟩ :=
    gainSeparation T W F S H (by linarith) z onF ker norm fail
  let w := z + δ • v
  have sw : On F w := fun i hi ↦ by simp [w,onF i hi,sv i hi]
  have kw : realMatrix T *ᵥ w = 0 := by
    unfold w
    rw [mulVec_add,mulVec_smul,ker,kv,smul_zero,add_zero]
  have bw : Interior F δ w := by
    refine ⟨sw,fun i hi ↦ ?_⟩
    obtain ⟨lo,up⟩ := box i hi
    obtain ⟨bot,top⟩ := abs_le.mp (bv i)
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor <;> nlinarith
  obtain ⟨y,sy,by',ky,same⟩ := fix.2 w bw kw
  refine ⟨f,w-y,⟨?_,?_,?_,?_⟩,bound,?_⟩
  · intro i hi
    simp [sw i hi,sy i (fun h ↦ hi (fix.1 h))]
  · intro i hi
    simp [same i hi]
  · rw [mulVec_sub,kw,ky,sub_zero]
  · intro i
    have range : 0 ≤ w i ∧ w i ≤ 1 := by
      by_cases hi : i ∈ F
      · exact ⟨pos.le.trans (bw.2 i hi).1,(bw.2 i hi).2⟩
      simp [sw i hi]
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith [(by' i).1,(by' i).2,range.1,range.2]
  have strict := sep y sy by' ky
  unfold w
  rw [mulVec_sub,mulVec_add,mulVec_smul,map_sub,map_add,map_smul,gain,smul_eq_mul]
  linarith

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Lifting on the support left by flexibility

Extend each restricted kernel vector by zero before rounding. Its
integer rounding is still zero outside the support, so the restricted
equations have cap one and admit the regular lifting theorem.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Gain RaiseSheet

theorem regularPart :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ a d, Flexible TUFamily a d := by
  intro a d ε pos
  refine ⟨ε,pos,?_⟩
  intro N n h k r T W U e rank frame comp fit p x level
  exact ⟨x,level,fun _ eq ↦ eq,fun z _ hz ↦ (integralKernel U).mpr fit z hz⟩

private theorem regularSupport {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {y : Fin N → ℝ} (round : Roundable T y) (F : Finset (Fin N))
    (nz : ∀ i ∈ F, y i ≠ 0) : Fits TUFamily (restrictCols F T) := by
  apply (integralKernel _).mp
  intro x hx
  have within : Within (pad F x) y := fun i hi ↦ off x i (fun mem ↦ nz i mem hi)
  have ker : realMatrix T *ᵥ pad F x = 0 := by
    rw [← restrict_real T (off x),show pad F x ∘ F.orderEmbOfFin rfl = x from funext (at_col x)]
    exact hx
  obtain ⟨z,hz,box⟩ := round _ within ker
  have zero : On F z := by
    intro i hi
    have bound := box i
    rw [off x i hi,Int.floor_zero,Int.ceil_zero] at bound
    exact le_antisymm bound.2 bound.1
  refine ⟨z ∘ F.orderEmbOfFin rfl,(restrict_int T zero).trans hz,fun j ↦ ?_⟩
  simpa only [at_col,Function.comp_apply] using box (F.orderEmbOfFin rfl j)

theorem flexLift :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ P a d, 0 < d → Flexible P a d → ClassLift P a d := by
  intro P a d hd flex
  obtain ⟨ε,L,pos,hL,solve⟩ := regularLift a d hd
  obtain ⟨δ,hδ,move⟩ := flex ε pos
  refine ⟨δ,L*d.factorial,hδ,Nat.mul_pos hL (Nat.factorial_pos d),?_⟩
  intro N h r T W rank frame fit x p box ht hw
  have self : Component T T id :=
    ⟨Function.injective_id,fun _ hx ↦ hx,fun _ _ _ hy _ ↦ hy⟩
  rw [← realGain_scale] at hw
  obtain ⟨y,⟨load,yt,yw⟩,_,round⟩ := move T W T id rank frame self fit _ x ⟨box,ht,hw⟩
  let F := univ.filter fun i ↦ y i ≠ 0
  have onF : On F y := fun i hi ↦ by simpa [F] using hi
  have reg := regularSupport (y := y) round F (fun i hi ↦ (mem_filter.mp hi).2)
  rw [realGain_scale] at yw
  obtain ⟨z,_,word,zt,zw⟩ := ClassRounds.support (P := TUFamily) solve hL frame
    ((gainRank_le ..).trans rank) reg y p onF load yt yw
  exact ⟨z,word,zt,zw⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # A uniform proof for either of two families -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

private theorem flexEither {P Q : Gain.Family} {a d : ℕ}
    (hp : Flexible P a d) (hq : Flexible Q a d) :
    Flexible (either P Q) a d := by
  intro ε pos
  obtain ⟨δ,dp,left⟩ := hp ε pos
  obtain ⟨σ,sp,right⟩ := hq ε pos
  refine ⟨min δ σ,lt_min dp sp,?_⟩
  rintro N n h k r T W U e rank frame comp (p|q) b x ⟨load,ker,gain⟩
  · exact left T W U e rank frame comp p b x
      ⟨fun i ↦ ⟨(load i).1,(load i).2.trans (min_le_left _ _)⟩,ker,gain⟩
  exact right T W U e rank frame comp q b x
    ⟨fun i ↦ ⟨(load i).1,(load i).2.trans (min_le_right _ _)⟩,ker,gain⟩

theorem admitsEither :
    ∀ (P Q : Gain.Family), Admits P → Admits Q → Admits (either P Q) := by
  intro P Q p q
  constructor
  · rintro N h n T (hp|hq) s hs π onto
    · exact Or.inl (p.copies _ hp s hs π onto)
    exact Or.inr (q.copies _ hq s hs π onto)
  · rintro N h T (hp|hq) S
    · exact Or.inl (p.restrict _ hp S)
    exact Or.inr (q.restrict _ hq S)
  intro c
  obtain ⟨A,sa,⟨k,pa⟩,fa⟩ := p.transfer c
  obtain ⟨B,sb,⟨l,pb⟩,fb⟩ := q.transfer c
  refine ⟨either A B,?_,⟨max k l,?_⟩,fun a d hd ↦ flexEither (fa a d hd) (fb a d hd)⟩
  · rintro N h T (ha|hb) s hs
    · exact Or.inl (sa _ ha s hs)
    exact Or.inr (sb _ hb s hs)
  rintro N h T (hp|hq) one lim
  · obtain ⟨Z,bound,ok⟩ := pa T hp one lim
    exact ⟨Z,bound.trans (le_max_left _ _),Or.inl ok⟩
  obtain ⟨Z,bound,ok⟩ := pb T hq one lim
  exact ⟨Z,bound.trans (le_max_right _ _),Or.inr ok⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Interpreting the encoded factors as equation families -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

open DisplayTree Terminals Binary

theorem treeReads :
    ∀ E P, Gain.Represents E P → (∀ X, P 0 X) →
      ∀ h, Gain.Represents (products E h) (tree P h) := by
  intro E P rep zero
  have leafRep : Gain.Represents (leaf E) P := by
    rintro n L z (⟨rfl,_⟩|⟨y,ok,_⟩)
    · exact zero L
    exact rep _ _ y ok
  intro h
  induction h with
  | zero => exact leafRep
  | succ h ih =>
    rintro n L z (l|⟨X,V,Y,u,v,rfl,left,right,_⟩)
    · exact Or.inl (leafRep n L z l)
    exact Or.inr (parallelJoin _ _ X V Y (ih _ _ _ left) (ih _ _ _ right))

theorem orientation {q : ℕ} {P : Gain.Family}
    (rep : ∀ {n : ℕ} (F : Terminals.Frame n), F.Valid q → P n (dual F.space)) :
    Gain.Represents (reported q) (either (WingFamily q) P) := by
  rintro n X _ ⟨b,F,z,ok,eq,aux,_⟩
  have rev : Shore.polar b F.space = X := by rw [← eq]; cases b <;> simp [Shore.polar]
  rw [← rev]
  cases b
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,wing,_⟩ := aux
    exact Or.inl wing
  exact Or.inr (rep F ok)

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Circuits Matrix

def Inside {n : ℕ} (l u x : Fin n → ℝ) : Prop := ∀ i, l i ≤ x i ∧ x i ≤ u i

end GroupOptimization.DeltaModularIP.Shared.Terrain

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Circuits Matrix

variable {n k : ℕ}

private theorem coord (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    g x = (fun i ↦ g (Pi.single i 1)) ⬝ᵥ x := by
  have eq : ∑ i, x i • (Pi.single i 1 : Fin n → ℝ) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [ne.symm]
    · simp
  rw [dotProduct_comm]
  calc
    g x = g (∑ i, x i • (Pi.single i 1 : Fin n → ℝ)) := congrArg g eq.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,dotProduct]

private theorem separate {M : Matrix (Fin k) (Fin n) ℤ} {b l u : Fin n → ℝ}
    (bad : ¬ ∃ v : Fin k → ℝ, Inside l u (b + (realMatrix M)ᵀ *ᵥ v)) :
    ∃ y ∈ null M, ∀ x, Inside l u x → y ⬝ᵥ x < y ⬝ᵥ b := by
  let U := LinearMap.range (realMatrix M)ᵀ.mulVecLin
  obtain ⟨s, hs⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  let g := s.comp U.mkQ
  have ker (v) : g v = 0 ↔ v ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      have eq : U.mkQ (g v) = U.mkQ v := LinearMap.congr_fun hs (U.mkQ v)
      exact eq.symm.trans (by rw [h,map_zero])
    · intro h
      change s (U.mkQ v) = 0
      change U.mkQ v = 0 at h
      rw [h,map_zero]
  have miss : g b ∉ g '' Set.Icc l u := by
    rintro ⟨x, hx, h⟩
    obtain ⟨v, hv⟩ := (ker (x - b)).mp (by rw [map_sub,h,sub_self])
    change (realMatrix M)ᵀ *ᵥ v = x - b at hv
    apply bad
    refine ⟨v, ?_⟩
    rw [hv,add_sub_cancel]
    exact fun i ↦ ⟨hx.1 i,hx.2 i⟩
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    ((convex_Icc l u).linear_image g)
    (isCompact_Icc.image g.continuous_of_finiteDimensional).isClosed miss
  let d := f.toLinearMap.comp g
  let y := fun i ↦ d (Pi.single i 1)
  have read (x) : f (g x) = y ⬝ᵥ x := coord d x
  refine ⟨y, ?_, ?_⟩
  · change realMatrix M *ᵥ y = 0
    funext i
    have hy (v : Fin k → ℝ) : realMatrix M *ᵥ y ⬝ᵥ v = 0 := by
      have hz := (ker ((realMatrix M)ᵀ *ᵥ v)).mpr ⟨v,rfl⟩
      rw [← vecMul_transpose, ← dotProduct_mulVec, ← read, hz, map_zero]
    simpa using hy (Pi.single i 1)
  intro x hx
  rw [← read,← read]
  exact (below (g x) ⟨x,⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩,rfl⟩).trans above

theorem circuitIntervals :
    ∀ {n k : ℕ} (M : Matrix (Fin k) (Fin n) ℤ) (b l u : Fin n → ℝ),
      (∀ i, l i ≤ u i) →
      (∀ z, Circuit (null M) z → ∃ x, Inside l u x ∧ realGain z ⬝ᵥ x = realGain z ⬝ᵥ b) →
      ∃ v : Fin k → ℝ, Inside l u (b + (realMatrix M)ᵀ *ᵥ v) := by
  intro n k M b l u ok test
  by_contra bad
  obtain ⟨y, hy, sep⟩ := separate bad
  let x := fun i ↦ if 0 < y i then u i else l i
  have inside : Inside l u x := by
    intro i
    unfold x
    split
    · exact ⟨ok i,le_rfl⟩
    exact ⟨le_rfl,ok i⟩
  have comp (q : Fin n → ℤ) (hq : Circuit (null M) q)
      (hc : Conforms (realVec q) y) : realVec q ⬝ᵥ b ≤ realVec q ⬝ᵥ x := by
    obtain ⟨w, hw, eq⟩ := test q hq
    change realVec q ⬝ᵥ w = realVec q ⬝ᵥ b at eq
    rw [← eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases lt_trichotomy (y i) 0 with neg | zero | pos
    · have hq' : realVec q i ≤ 0 := nonpos_of_mul_nonneg_left (hc i).2 neg
      simpa only [x,ite_eq_right neg.not_gt] using mul_le_mul_of_nonpos_left (hw i).1 hq'
    · rw [(hc i).1 zero, zero_mul, zero_mul]
    · have hq' : 0 ≤ realVec q i := nonneg_of_mul_nonneg_left (hc i).2 pos
      simpa only [x,ite_eq_left pos] using mul_le_mul_of_nonneg_left (hw i).2 hq'
  obtain ⟨L, hL⟩ := decomposition (stable_null M) hy
  have aux (l : List (Term (Fin n))) (sub : ∀ t ∈ l, t ∈ L) :
      total l ⬝ᵥ b ≤ total l ⬝ᵥ x := by
    induction l with
    | nil => simp
    | cons t l ih =>
      obtain ⟨hp, hq, hc⟩ := hL.terms t (sub t List.mem_cons_self)
      rw [total_cons, add_dotProduct, add_dotProduct, Term.value, smul_dotProduct, smul_dotProduct]
      exact add_le_add (mul_le_mul_of_nonneg_left (comp _ hq hc) hp.le)
        (ih fun _ h ↦ sub _ (List.mem_cons_of_mem _ h))
  apply (sep x inside).not_ge
  rw [← hL.sum]
  exact aux L (fun _ h ↦ h)

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Testing a potential by local differences of signed heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

/-- A comparison is local to a block, and its two endpoint heights
differ by a ternary linear function of the block coordinates.
Fixed vertices of the involution have height zero. -/
structure Atlas (n : ℕ) where
  I : Type
  J : Type
  V : Type
  [finite : Fintype V]
  G : Mirror V
  owner : Fin n → I
  block : J → I
  left : J → V
  right : J → V
  z : J → Fin n → ℤ
  sites : I → V → Prop

attribute [instance] Atlas.finite

namespace Atlas

variable (D : Atlas n)

def Odd (p : D.V → ℝ) := ∀ v, p (D.G.rev v) = -p v

def value (j : D.J) (p : D.V → ℝ) := p (D.left j) - p (D.right j)

def reads (j : D.J) (x : Fin n → ℝ) := realGain (D.z j) ⬝ᵥ x

def Realizes (x : Fin n → ℝ) (p : D.V → ℝ) :=
  D.Odd p ∧ ∀ j, D.reads j x = D.value j p

def Passes (l u : Fin n → ℝ) (p : D.V → ℝ) :=
  ∀ j, ∃ x, Inside l u x ∧ D.reads j x = D.value j p

def Integral (p : D.V → ℝ) := ∀ v, ∃ a : ℤ, p v = a

structure Local : Prop where
  unit : ∀ j i, |D.z j i| ≤ 1
  support : ∀ j i, D.z j i ≠ 0 → D.owner i = D.block j
  ends : ∀ j, D.sites (D.block j) (D.left j) ∧ D.sites (D.block j) (D.right j)
  link : ∀ j, D.G.rev (D.left j) ≠ D.left j → D.G.rev (D.right j) ≠ D.right j →
    D.left j = D.right j ∨ D.G.adj (D.left j) (D.right j)
  clique : ∀ i v w, D.sites i v → D.sites i w → D.G.rev v ≠ v → D.G.rev w ≠ w →
    v = w ∨ v = D.G.rev w ∨ D.G.adj v w ∨ D.G.adj v (D.G.rev w)

structure Valid : Prop extends D.Local where
  unique : ∀ x p q, D.Realizes x p → D.Realizes x q → p = q
  lift : ∀ l u p, (∀ i, l i ≤ u i) → D.Odd p → D.Passes l u p →
    ∃ x, Inside l u x ∧ D.Realizes x p
  lattice : ∀ (l u : Fin n → ℤ) p, (∀ i, l i ≤ u i) → D.Odd p → D.Integral p →
    D.Passes (realGain l) (realGain u) p →
    ∃ x : Fin n → ℤ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ D.Realizes (realGain x) p

def Presents (U : Matrix (Fin k) (Fin n) ℤ) (F : Finset (Fin n)) :=
  ∀ x, On F x → (realMatrix U *ᵥ x = 0 ↔ ∃ p, D.Realizes x p)

def Bounded (F : Finset (Fin n)) (H : ℕ) :=
  ∀ x p, On F x → (∀ i, |x i| ≤ 1) → D.Realizes x p → ∀ v, |p v| ≤ H

end Atlas

def views (q : ℕ) (h : Option ℕ) : Gain.Family := fun n X ↦
  ∃ (k : ℕ) (U : Matrix (Fin k) (Fin n) ℤ) (D : Atlas n),
    Cap.rowSpace U = X ∧ D.Valid ∧ D.Presents U univ ∧ D.G.Pack univ q ∧
      ∀ H, h = some H → D.Bounded univ H

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Identifying equal signed heights after zero pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

namespace Atlas

variable (D : Atlas n)

def live (F : Finset (Fin n)) (j : D.J) := F.filter fun i ↦ D.z j i ≠ 0

def Clean (F : Finset (Fin n)) :=
  ∀ j, D.live F j = ∅ → D.left j = D.right j

def Killed (F : Finset (Fin n)) (v : D.V) :=
  ∀ x p, On F x → D.Realizes x p → p v = 0

def Forced (F : Finset (Fin n)) (v : D.V) :=
  ∀ p, D.Odd p → (∀ j, D.live F j = ∅ → D.value j p = 0) → p v = 0

end Atlas

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Quotient by the comparisons with no live coordinate

Identify both endpoints and their reverses. Keep the original tests,
including those whose endpoints become equal. Fixed classes are
isolated and every other adjacency comes from the original graph.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Collapse

open Finset Gain
open scoped Classical

variable {n : ℕ} (D : Atlas n) (F : Finset (Fin n))

inductive Joined : D.V → D.V → Prop
  | refl (v) : Joined v v
  | edge (j) (pin : D.live F j = ∅) : Joined (D.left j) (D.right j)
  | opposite (j) (pin : D.live F j = ∅) : Joined (D.G.rev (D.left j)) (D.G.rev (D.right j))
  | symm {v w} (p : Joined v w) : Joined w v
  | trans {v w u} (p : Joined v w) (q : Joined w u) : Joined v u

def classes : Setoid D.V where
  r := Joined D F
  iseqv := ⟨Joined.refl,Joined.symm,Joined.trans⟩

abbrev Label := Quotient (classes D F)

def label : D.V → Label D F := Quotient.mk (classes D F)

theorem onto : Function.Surjective (label D F) := Quotient.mk_surjective

theorem same {x y} : label D F x = label D F y ↔ Joined D F x y :=
  ⟨Quotient.exact,@Quotient.sound D.V (classes D F) x y⟩

theorem Joined.flip {D : Atlas n} {F : Finset (Fin n)} {v w}
    (p : Joined D F v w) : Joined D F (D.G.rev v) (D.G.rev w) := by
  induction p with
  | refl => exact .refl _
  | edge j pin => exact .opposite j pin
  | opposite j pin =>
    rw [Mirror.rev_rev,Mirror.rev_rev]
    exact .edge j pin
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

def turn : Label D F → Label D F :=
  Quotient.lift (fun v ↦ label D F (D.G.rev v))
    (fun _ _ h ↦ (same D F).mpr (Joined.flip h))

theorem inv : Function.Involutive (turn D F) := by
  intro u
  obtain ⟨v,rfl⟩ := onto D F u
  exact congrArg (label D F) (D.G.inv v)

theorem flip_ne {u} (ne : turn D F u ≠ u) : turn D F (turn D F u) ≠ turn D F u :=
  (inv D F).injective.ne ne

def graph : Mirror (Label D F) where
  rev := turn D F
  inv := inv D F
  adj u v := turn D F u ≠ u ∧ turn D F v ≠ v ∧
    ∃ x y, label D F x = u ∧ label D F y = v ∧ D.G.adj x y
  symm := by
    rintro _ _ ⟨hu,hv,x,y,rfl,rfl,edge⟩
    exact ⟨hv,hu,y,x,rfl,rfl,D.G.symm edge⟩
  flip := by
    rintro _ _ ⟨hu,hv,x,y,rfl,rfl,edge⟩
    exact ⟨flip_ne D F hu,flip_ne D F hv,D.G.rev x,D.G.rev y,rfl,rfl,D.G.flip edge⟩
  free := fun h ↦ h.1

def atlas : Atlas n where
  I := D.I
  J := D.J
  V := Label D F
  finite := Fintype.ofSurjective _ (onto D F)
  G := graph D F
  owner := D.owner
  block := D.block
  left := label D F ∘ D.left
  right := label D F ∘ D.right
  z := D.z
  sites i u := ∃ v, label D F v = u ∧ D.sites i v

theorem clean : (atlas D F).Clean F :=
  fun j pin ↦ (same D F).mpr (.edge (D := D) j pin)

theorem free {v} (ne : turn D F (label D F v) ≠ label D F v) : D.G.rev v ≠ v :=
  fun h ↦ ne (congrArg (label D F) h)

theorem localTests (ok : D.Local) : (atlas D F).Local := by
  refine ⟨ok.unit,ok.support,?_,?_,?_⟩
  · intro j
    exact ⟨⟨_,rfl,(ok.ends j).1⟩,⟨_,rfl,(ok.ends j).2⟩⟩
  · intro j left right
    rcases ok.link j (free D F left) (free D F right) with eq | edge
    · exact .inl (congrArg (label D F) eq)
    exact .inr ⟨left,right,_,_,rfl,rfl,edge⟩
  rintro i _ _ ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩ left right
  rcases ok.clique i v w hv hw (free D F left) (free D F right) with eq | eq | edge | edge
  · exact .inl (congrArg (label D F) eq)
  · exact .inr (.inl (congrArg (label D F) eq))
  · exact .inr (.inr (.inl ⟨left,right,v,w,rfl,rfl,edge⟩))
  exact .inr (.inr (.inr ⟨left,flip_ne D F (u := label D F w) right,v,D.G.rev w,rfl,rfl,edge⟩))

end GroupOptimization.DeltaModularIP.Shared.Terrain.Collapse

end

/-! # Connectivity of the nonfixed classes

Every vertex in such a class is free. A generating identification
therefore gives an equality or an edge, also on the reversed sheet.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Collapse

open Finset Gain
open scoped Classical

variable {n : ℕ} {D : Atlas n} {F : Finset (Fin n)}

private noncomputable def fiber {V U : Type} [Fintype V] (π : V → U) (u : U) :=
  univ.filter fun v ↦ π v = u

private theorem mem {V U : Type} [Fintype V] {π : V → U} {u : U} {v : V}
    (h : π v = u) : v ∈ fiber π u := mem_filter.mpr ⟨mem_univ _,h⟩

private theorem walk {u : Label D F} (ok : D.Local) (ne : turn D F u ≠ u)
    {x y} (path : Joined D F x y) (hx : label D F x = u) :
    ∃ k, D.G.Walk (fiber (label D F) u) k x y := by
  have nonfixed {v} (h : label D F v = u) : D.G.rev v ≠ v :=
    free D F (by rw [h]; exact ne)
  induction path with
  | refl => exact ⟨0,.here (mem hx)⟩
  | edge j pin =>
    have hy := ((same D F).mpr (.edge j pin)).symm.trans hx
    rcases ok.link j (nonfixed hx) (nonfixed hy) with eq | edge
    · rw [← eq]
      exact ⟨0,.here (mem hx)⟩
    exact ⟨1,.step (mem hx) edge (.here (mem hy))⟩
  | opposite j pin =>
    have hy := ((same D F).mpr (.opposite j pin)).symm.trans hx
    have orig {v} (h : label D F (D.G.rev v) = u) : D.G.rev v ≠ v :=
      fun eq ↦ nonfixed h (congrArg D.G.rev eq)
    rcases ok.link j (orig hx) (orig hy) with eq | edge
    · rw [← eq]
      exact ⟨0,.here (mem hx)⟩
    exact ⟨1,.step (mem hx) (D.G.flip edge) (.here (mem hy))⟩
  | symm p ih =>
    obtain ⟨_,rev⟩ := ih (((same D F).mpr p).trans hx)
    exact ⟨_,rev.symm⟩
  | trans p _ ih ij =>
    obtain ⟨_,first⟩ := ih hx
    obtain ⟨_,last⟩ := ij (((same D F).mpr p).symm.trans hx)
    exact ⟨_,first.trans last⟩

theorem contraction (ok : D.Local) (F : Finset (Fin n)) :
    D.G.Contraction (atlas D F).G (label D F) := by
  refine ⟨onto D F,fun _ ↦ rfl,fun _ _ e ↦ e.2.2,?_⟩
  intro x y eq ne
  exact walk (u := label D F x) ok ne ((same D F).mp eq) rfl

end GroupOptimization.DeltaModularIP.Shared.Terrain.Collapse

/-! # Descending height solutions through zero pins

Every height function on the quotient pulls back to the same tests.
For the converse on the retained support the empty tests force equal
heights. The odd difference of two point indicators detects every
nonfixed class, so a forced zero must project to a fixed class.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Gain
open scoped Classical

namespace Collapse

variable {n k H : ℕ} {D : Atlas n} {F : Finset (Fin n)}

private theorem pull {x : Fin n → ℝ} {p : Label D F → ℝ}
    (real : (atlas D F).Realizes x p) : D.Realizes x (p ∘ label D F) :=
  ⟨fun v ↦ real.1 (label D F v),real.2⟩

private theorem descend {x : Fin n → ℝ} {p : Label D F → ℝ}
    (real : D.Realizes x (p ∘ label D F)) : (atlas D F).Realizes x p := by
  refine ⟨?_,real.2⟩
  intro u
  obtain ⟨v,rfl⟩ := onto D F u
  exact real.1 v

private theorem valid (ok : D.Valid) (F : Finset (Fin n)) : (atlas D F).Valid := by
  refine ⟨localTests D F ok.toLocal,?_,?_,?_⟩
  · intro x p q hp hq
    have eq := ok.unique x _ _ (pull hp) (pull hq)
    funext u
    obtain ⟨v,rfl⟩ := onto D F u
    exact congrFun eq v
  · intro l u p ord odd tests
    obtain ⟨x,hx,real⟩ := ok.lift l u (p ∘ label D F) ord (fun v ↦ odd (label D F v)) tests
    exact ⟨x,hx,descend (D := D) (F := F) (p := p) real⟩
  intro l u p ord odd ints tests
  obtain ⟨x,hx,real⟩ := ok.lattice l u (p ∘ label D F) ord (fun v ↦ odd (label D F v))
    (fun v ↦ ints (label D F v)) tests
  exact ⟨x,hx,descend (D := D) (F := F) (p := p) real⟩

private theorem bounded (bound : D.Bounded F H) : (atlas D F).Bounded F H := by
  intro x p supp box real u
  obtain ⟨v,rfl⟩ := onto D F u
  exact bound x _ supp box (pull real) v

private theorem equalEnds {x : Fin n → ℝ} {p : D.V → ℝ}
    (supp : On F x) (real : D.Realizes x p) (j) (pin : D.live F j = ∅) :
    p (D.left j) = p (D.right j) := by
  apply sub_eq_zero.mp
  change D.value j p = 0
  rw [← real.2 j,Atlas.reads,dotProduct]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ F
  · have zero : D.z j i = 0 := by
      by_contra nz
      have mem : i ∈ D.live F j := mem_filter.mpr ⟨hi,nz⟩
      rw [pin] at mem
      exact notMem_empty _ mem
    simp [realGain,zero]
  rw [supp i hi,mul_zero]

private theorem constant {x : Fin n → ℝ} {p : D.V → ℝ}
    (supp : On F x) (real : D.Realizes x p) {v w} (path : Joined D F v w) : p v = p w := by
  induction path with
  | refl => rfl
  | edge j pin => exact equalEnds supp real j pin
  | opposite j pin => rw [real.1,real.1,equalEnds supp real j pin]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

private theorem presents {U : Matrix (Fin k) (Fin n) ℤ} (pres : D.Presents U F) :
    (atlas D F).Presents U F := by
  intro x supp
  rw [pres x supp]
  constructor
  · rintro ⟨p,real⟩
    let q : Label D F → ℝ := Quotient.lift p (fun _ _ h ↦ constant supp real h)
    exact ⟨q,descend (D := D) (F := F) (p := q) real⟩
  rintro ⟨q,real⟩
  exact ⟨_,pull real⟩

private theorem fixed (v : D.V) (force : D.Forced F v) :
    turn D F (label D F v) = label D F v := by
  by_contra ne
  let a := fun u : Label D F ↦ if u = label D F v then (1 : ℝ) else 0
  let p := fun w ↦ a (label D F w) - a (turn D F (label D F w))
  have odd : D.Odd p := by
    intro w
    change a (turn D F (label D F w)) - a (turn D F (turn D F (label D F w))) = -p w
    rw [inv D F,neg_sub]
  have zeros (j) (pin : D.live F j = ∅) : D.value j p = 0 := by
    unfold Atlas.value p
    rw [(same D F).mpr (.edge j pin),sub_self]
  have eq := force p odd zeros
  simp [p,a,ne] at eq

end Collapse

/-- Every equality with no active position becomes an identity. Coordinates
and equation generators are unchanged. -/
theorem contract :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n k H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ) (F : Finset (Fin n)),
      D.Valid → D.Presents U F → D.Bounded F H →
      ∃ (E : Atlas n) (π : D.V → E.V), E.Valid ∧ E.Clean F ∧ E.Presents U F ∧ E.Bounded F H ∧
        D.G.Contraction E.G π ∧ ∀ v, D.Forced F v → E.G.rev (π v) = π v := by
  intro n k H D U F ok pres bound
  exact ⟨Collapse.atlas D F,Collapse.label D F,Collapse.valid ok F,Collapse.clean D F,
    Collapse.presents pres,Collapse.bounded bound,Collapse.contraction ok.toLocal F,
    fun v force ↦ Collapse.fixed v force⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Rounding heights against integral test intervals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

def Achieves (z : Fin n → ℤ) (l u : Fin n → ℝ) (a : ℝ) :=
  ∃ x, Inside l u x ∧ realGain z ⬝ᵥ x = a

def Preserves (a b : ℝ) :=
  (∀ k : ℤ, a ≤ k → b ≤ k) ∧ (∀ k : ℤ, k ≤ a → k ≤ b)

def truncate (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else -⌊-x⌋

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Local zero certificates for signed heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

namespace Atlas

variable (D : Atlas n)

def Close (B : Finset D.V) (r : ℕ) (w : D.V) :=
  ∃ v ∈ B, D.G.Near univ r v w

def touches (B : Finset D.V) (r : ℕ) (i : D.I) :=
  ∃ w, D.sites i w ∧ D.G.rev w ≠ w ∧ D.Close B r w

def zone (B : Finset D.V) (r : ℕ) :=
  univ.filter fun i ↦ D.touches B r (D.owner i)

/-- Free comparisons and those meeting a ground point both have
a length. Its value counts active coordinates in the test. -/
def Step (j : D.J) (a b : D.V) :=
  (D.left j = a ∧ D.right j = b) ∨ (D.right j = a ∧ D.left j = b) ∨
  (D.G.rev (D.left j) = a ∧ D.G.rev (D.right j) = b) ∨
  (D.G.rev (D.right j) = a ∧ D.G.rev (D.left j) = b)

inductive Path (F : Finset (Fin n)) : ℕ → D.V → D.V → Prop
  | here (v) : Path F 0 v v
  | cons {j a b c m} (step : D.Step j a b) (tail : Path F m b c) :
      Path F ((D.live F j).card + m) a c

end Atlas

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Pinning comparisons along a path to the opposite height

Up to the first fixed vertex each nontrivial comparison costs at least
one live position. Thus the pins chosen along a path stay within its
cost radius. Pinning a short negative walk and its reverse then removes
a whole stable bad set from the surviving vertices of the contraction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Gain Matrix
open scoped Classical

variable {n m r R : ℕ} {D : Atlas n} {F S T : Finset (Fin n)} {B : Finset D.V}
  {a b c : D.V} {j : D.J}

private theorem stepLink (ok : D.Local) (step : D.Step j a b)
    (ha : D.G.rev a ≠ a) (hb : D.G.rev b ≠ b) : a = b ∨ D.G.adj a b := by
  rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ok.link j ha hb
  · exact (ok.link j hb ha).imp Eq.symm D.G.symm
  · exact (ok.link j (fun h ↦ ha (congrArg D.G.rev h)) (fun h ↦ hb (congrArg D.G.rev h))).imp
      (congrArg D.G.rev) D.G.flip
  exact (ok.link j (fun h ↦ hb (congrArg D.G.rev h)) (fun h ↦ ha (congrArg D.G.rev h))).imp
    (fun h ↦ congrArg D.G.rev h.symm) (fun h ↦ D.G.flip (D.G.symm h))

private theorem stepZone (ok : D.Local) (stable : D.G.Stable B) (step : D.Step j a b)
    (ha : D.G.rev a ≠ a) (near : D.Close B r a) (le : r ≤ R) :
    D.live F j ⊆ D.zone B R := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [ok.support j i (mem_filter.mp hi).2]
  have site : D.sites (D.block j) a ∨ D.sites (D.block j) (D.G.rev a) := by
    rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl (ok.ends j).1
    · exact .inl (ok.ends j).2
    · exact .inr (by simpa using (ok.ends j).1)
    exact .inr (by simpa using (ok.ends j).2)
  obtain ⟨v,hv,path⟩ := near
  rcases site with h | h
  · exact ⟨a,h,ha,v,hv,path.mono Subset.rfl le⟩
  refine ⟨D.G.rev a,h,?_,D.G.rev v,stable v hv,(path.flip (.univ _)).mono Subset.rfl le⟩
  rw [D.G.rev_rev]
  exact Ne.symm ha

private theorem emptyLive (sub : S ⊆ T) (pin : D.live T j = ∅) : D.live S j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨mem,nz⟩ := mem_filter.mp hi
  have h : i ∈ D.live T j := mem_filter.mpr ⟨sub mem,nz⟩
  rw [pin] at h
  exact notMem_empty _ h

private theorem stepEqual (step : D.Step j a b) {p : D.V → ℝ} (odd : D.Odd p)
    (test : D.value j p = 0) : p a = p b := by
  have eq : p (D.left j) = p (D.right j) := sub_eq_zero.mp test
  rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact eq
  · exact eq.symm
  · rw [odd,odd,eq]
  rw [odd,odd,eq]

private theorem pinPath (ok : D.Local) (clean : D.Clean F) (stable : D.G.Stable B)
    (path : D.Path F m a c) (near : D.G.rev a = a ∨ D.Close B r a) (size : r + m ≤ R) :
    ∃ Z ⊆ D.zone B R, Z.card ≤ m ∧ ∀ p, D.Odd p →
      (∀ j, D.live (F \ Z) j = ∅ → D.value j p = 0) → p a = 0 ∨ p a = p c := by
  induction path generalizing r with
  | here v => exact ⟨∅,empty_subset _,by simp,fun _ _ _ ↦ .inr rfl⟩
  | @cons j a b c m step tail ih =>
    by_cases ha : D.G.rev a = a
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      intro p odd _
      left
      have h := odd a
      rw [ha] at h
      linarith
    by_cases same : a = b
    · subst b
      obtain ⟨Z,sub,cost,cert⟩ := ih near (by omega)
      exact ⟨Z,sub,by omega,cert⟩
    have pos : 0 < (D.live F j).card := by
      apply card_pos.mpr
      apply nonempty_iff_ne_empty.mpr
      intro pin
      apply same
      have eq := clean j pin
      rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [eq]
    have close := near.resolve_left ha
    have next : D.G.rev b = b ∨ D.Close B (r+1) b := by
      by_cases hb : D.G.rev b = b
      · exact .inl hb
      obtain ⟨v,hv,walk⟩ := close
      have edge := (stepLink ok step ha hb).resolve_left same
      exact .inr ⟨v,hv,walk.trans ⟨1,le_rfl,.step (mem_univ _) edge (.here (mem_univ _))⟩⟩
    obtain ⟨Z,sub,cost,cert⟩ := ih next (by omega)
    refine ⟨D.live F j ∪ Z,union_subset (stepZone ok stable step ha close (by omega)) sub,
      (card_union_le _ _).trans (Nat.add_le_add le_rfl cost),?_⟩
    intro p odd tests
    have pin : D.live (F \ (D.live F j ∪ Z)) j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨h,nz⟩ := mem_filter.mp hi
      obtain ⟨mem,miss⟩ := mem_sdiff.mp h
      exact miss (mem_union_left _ (mem_filter.mpr ⟨mem,nz⟩))
    rw [stepEqual step odd (tests j pin)]
    exact cert p odd fun k h ↦ tests k (emptyLive (sdiff_subset_sdiff Subset.rfl subset_union_right) h)

theorem anchorOf (opp : (
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n H : ℕ} (D : Atlas n) (F : Finset (Fin n)), D.Valid → D.Bounded F H →
      ∀ v, ∃ m ≤ 2*H, D.Path F m v (D.G.rev v))) :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n H : ℕ} (D : Atlas n) (F : Finset (Fin n)), D.Valid → D.Clean F →
      D.Bounded F H → ∀ (B : Finset D.V), D.G.Stable B →
      ∀ v ∈ B, ∃ Z ⊆ D.zone B (2*H), Z.card ≤ 2*H ∧ D.Forced (F \ Z) v := by
  intro n H D F ok clean bound B stable v hv
  obtain ⟨m,le,path⟩ := opp D F ok bound v
  have near : D.Close B 0 v := ⟨v,hv,0,le_rfl,.here (mem_univ _)⟩
  obtain ⟨Z,sub,cost,cert⟩ := pinPath ok.toLocal clean stable path (.inr near)
    (R := 2*H) (by omega)
  refine ⟨Z,sub,cost.trans le,?_⟩
  intro p odd tests
  rcases cert p odd tests with h | h
  · exact h
  rw [odd v] at h
  linarith

private theorem walkSet {V : Type} {G : Mirror V} {A : Finset V} {u v : V}
    (walk : G.Walk A m u v) : ∃ B, B.card ≤ m+1 ∧ G.Walk B m u v := by
  induction walk with
  | here hv => exact ⟨{_},by simp,.here (mem_singleton_self _)⟩
  | @step k u v w hu edge tail ih =>
    obtain ⟨B,le,path⟩ := ih
    exact ⟨insert u B,(card_insert_le _ _).trans (Nat.succ_le_succ le),
      .step (mem_insert_self _ _) edge (path.mono (subset_insert _ _))⟩

private theorem shortSet {V : Type} {G : Mirror V} {A : Finset V} {K : ℕ}
    (short : G.Short A K) : ∃ B : Finset V, B.card ≤ 2*(K+1) ∧ G.Stable B ∧ G.Bad B := by
  obtain ⟨v,ne,m,le,walk⟩ := short
  obtain ⟨B,size,path⟩ := walkSet walk
  refine ⟨B ∪ B.image G.rev,?_,?_,m,v,ne,m,le_rfl,path.mono subset_union_left⟩
  · refine (card_union_le _ _).trans ?_
    have h : (B.image G.rev).card ≤ B.card := card_image_le
    omega
  intro x hx
  rcases mem_union.mp hx with mem | mem
  · exact mem_union_right _ (mem_image_of_mem _ mem)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp mem
  exact mem_union_left _ (by simpa using hy)

theorem shortDropOf (one : (
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n H : ℕ} (D : Atlas n) (F : Finset (Fin n)), D.Valid → D.Clean F →
      D.Bounded F H → ∀ (B : Finset D.V), D.G.Stable B →
      ∀ v ∈ B, ∃ Z ⊆ D.zone B (2*H), Z.card ≤ 2*H ∧ D.Forced (F \ Z) v)) :
    open Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    ∀ {n k q K H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
      (F : Finset (Fin n)), D.Valid → D.Clean F → D.Presents U F → D.Bounded F H →
      D.G.Pack univ (q+1) → D.G.Short univ K →
        ∃ (Z : Finset (Fin n)) (E : Atlas n), Z.card ≤ 2*(K+1)*(2*H) ∧
          E.Valid ∧ E.Presents U (F \ Z) ∧ E.Bounded (F \ Z) H ∧ E.G.Pack univ q := by
  intro n k q K H D U F ok clean pres bound pack short
  obtain ⟨B,size,stable,bad⟩ := shortSet short
  choose Z sub cost cert using fun v : ↥B ↦ one D F ok clean bound B stable v v.property
  let S := univ.biUnion Z
  have forced (v) (hv : v ∈ B) : D.Forced (F \ S) v := by
    have incl : Z ⟨v,hv⟩ ⊆ S := fun _ hi ↦ mem_biUnion.mpr ⟨⟨v,hv⟩,mem_univ _,hi⟩
    intro p odd tests
    exact cert ⟨v,hv⟩ p odd fun j h ↦ tests j (emptyLive (sdiff_subset_sdiff Subset.rfl incl) h)
  have supp (x : Fin n → ℝ) (h : On (F \ S) x) : On F x :=
    fun i hi ↦ h i fun mem ↦ hi (sdiff_subset mem)
  obtain ⟨E,π,valid,_,presents,bounded,contr,fixed⟩ := contract D U (F \ S) ok
    (fun x h ↦ pres x (supp x h)) (fun x p h ↦ bound x p (supp x h))
  refine ⟨S,E,?_,valid,presents,bounded,packingContraction D.G E.G π contr q ?_⟩
  · refine (card_biUnion_le_card_mul univ Z (2*H) (fun v _ ↦ cost v)).trans
      (Nat.mul_le_mul_right _ ?_)
    simpa using size
  apply (pack.sdiff (subset_univ B) stable bad).mono
  intro v hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun mem ↦ (mem_filter.mp hv).2 (fixed v (forced v mem))⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Cutting out signed heights while retaining a margin -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

def reach (H : ℕ) (δ : ℝ) := 2*H + 1 + ⌊(H : ℝ) / δ⌋₊

def room (H : ℕ) := 2*(H : ℝ)+1

namespace Atlas

variable (D : Atlas n) (B : Finset D.V) (H : ℕ) (δ : ℝ) (p q : D.V → ℝ)

/-- Pay for each step beyond the initial neighborhood by a decrease
of at least the margin in absolute height. -/
def erase (v : D.V) :=
  ∃ m : ℕ, (m : ℝ)*δ + |p v| ≤ H ∧ D.Close B (2*H+1+m) v

def reset (v : D.V) := if D.erase B H δ p v then 0 else p v

structure Trimmed : Prop where
  odd : D.Odd q
  range : ∀ v, |q v| ≤ H
  vanishes : ∀ j, D.touches B (2*H) (D.block j) → D.value j q = 0
  agrees : ∀ j, ¬ D.touches B (reach H δ) (D.block j) → D.value j q = D.value j p
  lower : ∀ j, δ ≤ D.value j p → 0 ≤ D.value j q
  upper : ∀ j, D.value j p ≤ -δ → D.value j q ≤ 0

end Atlas

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # A common bound on the number of changes to any one position -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

namespace Atlas

variable {D : Atlas n} {B : Finset D.V} {i : D.I} {u v : D.V}

theorem Close.flip (near : D.Close B r u) (st : D.G.Stable B) : D.Close B r (D.G.rev u) := by
  obtain ⟨x,hx,path⟩ := near
  exact ⟨_,st _ hx,path.flip (Mirror.Stable.univ _)⟩

theorem Close.next (near : D.Close B r u) (edge : D.G.adj u v) : D.Close B (r+1) v := by
  obtain ⟨x,hx,path⟩ := near
  exact ⟨x,hx,path.trans ⟨1,le_rfl,.step (mem_univ _) edge (.here (mem_univ _))⟩⟩

theorem Close.mono (near : D.Close B r u) (le : r ≤ a) : D.Close B a u := by
  obtain ⟨x,hx,path⟩ := near
  exact ⟨x,hx,path.mono (Subset.refl _) le⟩

theorem spread (loc : D.Local) (st : D.G.Stable B) (touch : D.touches B r i)
    (site : D.sites i v) (free : D.G.rev v ≠ v) : D.Close B (r+1) v := by
  obtain ⟨w,hw,fw,near⟩ := touch
  rcases loc.clique _ _ _ site hw free fw with eq|eq|edge|edge
  · exact eq.symm ▸ near.mono (Nat.le_succ _)
  · exact eq.symm ▸ (near.flip st).mono (Nat.le_succ _)
  · exact near.next (D.G.symm edge)
  exact (near.flip st).next (D.G.symm edge)

end Atlas

theorem zoneOverlap :
    ∀ {n t b : ℕ} (D : Atlas n) (r : ℕ) (B : Fin t → Finset D.V),
      D.Local → (∀ i, D.G.Stable (B i)) →
      (∀ v, (univ.filter fun i ↦ ∃ w ∈ B i, D.G.Near univ (r+1) v w).card ≤ b) →
        Overlap (fun i ↦ D.zone (B i) r) b := by
  intro n t b D r B loc st bound j
  let A := univ.filter fun i ↦ j ∈ D.zone (B i) r
  by_cases ne : A.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have hit : D.touches (B i) r (D.owner j) := (mem_filter.mp (mem_filter.mp hi).2).2
    obtain ⟨v,site,free,_⟩ := hit
    apply (card_le_card _).trans (bound v)
    intro k hk
    have touch : D.touches (B k) r (D.owner j) := (mem_filter.mp (mem_filter.mp hk).2).2
    obtain ⟨w,hw,path⟩ := Atlas.spread loc (st k) touch site free
    exact mem_filter.mpr ⟨mem_univ _,w,hw,path.symm⟩
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)).trans_le (Nat.zero_le _)

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Erasing heights by a margin-dependent distance threshold -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

namespace Atlas

variable {H : ℕ} {δ : ℝ} {D : Atlas n} {B : Finset D.V} {p : D.V → ℝ} {u v : D.V}

private theorem flipErase (st : D.G.Stable B) (odd : D.Odd p) (h : D.erase B H δ p v) :
    D.erase B H δ p (D.G.rev v) := by
  obtain ⟨m,h,near⟩ := h
  exact ⟨m,by simpa [odd v] using h,near.flip st⟩

private theorem propagate (edge : D.G.adj u v) (gap : δ + |p v| ≤ |p u|)
    (fromU : D.erase B H δ p u) : D.erase B H δ p v := by
  obtain ⟨m,price,near⟩ := fromU
  exact ⟨m+1,by push_cast; linarith,near.next edge⟩

private theorem order (pos : 0 < δ) (odd : D.Odd p)
    (edge : D.G.rev u ≠ u → D.G.rev v ≠ v → u = v ∨ D.G.adj u v)
    (le : δ ≤ p u - p v) :
    D.reset B H δ p v ≤ D.reset B H δ p u := by
  have free (w : D.V) (nz : p w ≠ 0) : D.G.rev w ≠ w := by
    intro eq
    have h := odd w
    rw [eq] at h
    exact nz (by linarith)
  have ne : u ≠ v := by rintro rfl; linarith
  unfold reset
  split_ifs with hv hu hu
  · exact le_rfl
  · by_contra! h
    have neg : p v < 0 := by linarith
    have adj := (edge (free _ h.ne) (free _ neg.ne)).resolve_left ne
    apply hu
    apply propagate (D.G.symm adj) _ hv
    rw [abs_of_neg h,abs_of_neg neg]
    linarith
  · by_contra! h
    have hp : 0 < p u := by linarith
    have adj := (edge (free _ hp.ne') (free _ h.ne')).resolve_left ne
    apply hv
    apply propagate adj _ hu
    rw [abs_of_pos h,abs_of_pos hp]
    linarith
  linarith

private theorem eraseIn (loc : D.Local) (st : D.G.Stable B) (odd : D.Odd p)
    (bound : ∀ w, |p w| ≤ H) {i : D.I} (hit : D.touches B (2*H) i)
    (site : D.sites i v) : D.reset B H δ p v = 0 := by
  unfold reset
  by_cases f : D.G.rev v = v
  · have h := odd v
    rw [f] at h
    simp [show p v = 0 by linarith]
  exact ite_eq_left ⟨0,by simpa using bound v,spread loc st hit site f⟩

private theorem keepOut (pos : 0 < δ) (odd : D.Odd p)
    {i : D.I} (outside : ¬ D.touches B (reach H δ) i)
    (site : D.sites i v) : D.reset B H δ p v = p v := by
  by_cases f : D.G.rev v = v
  · have h := odd v
    rw [f] at h
    simp [reset,show p v = 0 by linarith]
  apply ite_eq_right
  rintro ⟨m,price,near⟩
  have le : m ≤ ⌊(H : ℝ) / δ⌋₊ :=
    Nat.le_floor ((le_div_iff₀ pos).mpr (by linarith [abs_nonneg (p v)]))
  exact outside ⟨v,site,f,near.mono (Nat.add_le_add_left le _)⟩

end Atlas

theorem reset :
    ∀ {n H : ℕ} (D : Atlas n) (B : Finset D.V) (δ : ℝ) (p : D.V → ℝ),
      D.Local → D.G.Stable B → 0 < δ → D.Odd p → (∀ v, |p v| ≤ H) →
        D.Trimmed B H δ p (D.reset B H δ p) := by
  intro n H D B δ p loc st pos odd bound
  constructor
  · intro v
    have eq : D.erase B H δ p (D.G.rev v) ↔ D.erase B H δ p v :=
      ⟨fun h ↦ by simpa [D.G.inv v] using Atlas.flipErase st odd h,Atlas.flipErase st odd⟩
    simp only [Atlas.reset,eq,odd v]
    split <;> simp
  · intro v
    unfold Atlas.reset
    split
    · simp
    exact bound v
  · intro j hit
    rw [Atlas.value,Atlas.eraseIn loc st odd bound hit (loc.ends j).1,
      Atlas.eraseIn loc st odd bound hit (loc.ends j).2,sub_self]
  · intro j outside
    rw [Atlas.value,Atlas.keepOut pos odd outside (loc.ends j).1,
      Atlas.keepOut pos odd outside (loc.ends j).2,Atlas.value]
  · intro j h
    exact sub_nonneg.mpr (Atlas.order pos odd (loc.link j) h)
  intro j h
  apply sub_nonpos.mpr
  refine Atlas.order pos odd (fun fr fl ↦ (loc.link j fl fr).imp Eq.symm D.G.symm) ?_
  unfold Atlas.value at h
  linarith

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Sorted terminal heights for a private potential block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Matrix

namespace Sorted

variable {n k : ℕ}

/-- The two edges of a path encode all three possible terminal differences. -/
def shift (a b c : Fin n → ℤ) (N : ℕ) (h : Fin 3 → ℤ) :=
  (N : ℤ) • c + (h 0 - h 1) • a + (h 1 - h 2) • b

def Fiber (T : Matrix (Fin k) (Fin n) ℤ) (a b c : Fin n → ℤ)
    (N : ℕ) (h : Fin 3 → ℤ) (x : Fin n → ℤ) :=
  ∃ v, (realMatrix T)ᵀ *ᵥ v = realGain (x - shift a b c N h)

def Bounds (I : Box n) (N : ℕ) (x : Fin n → ℤ) :=
  ∀ i, (N : ℤ) * I.lower i ≤ x i ∧ x i ≤ (N : ℤ) * I.upper i

def layer (N : ℕ) (h : Fin 3 → ℤ) (j : Fin N) (i : Fin 3) : ℤ :=
  (h i + j.val) / N

end Sorted

open Sorted

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Integral readings of the three private channels -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Circuits Binary PortMinor PortSign

variable {n k t : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {a b z : Fin n → ℤ}
  {u v : Fin t → ℚ}

theorem private_data (g : Given T a b u v) :
    T.IsTotallyUnimodular ∧ LinearIndependent ℚ (rat T).row ∧
      triangle (dual (Cap.rowSpace T)) (observe a) (observe b) := by
  have zero : observe (0 : Fin n → ℤ) = 0 := by ext; simp [observe,dotProduct]
  have silent : channel (dual (Cap.rowSpace T)) 0 := fun _ _ _ _ ↦ .inl rfl
  cases g with
  | none tu full =>
    rw [zero,triangle,sub_zero]
    exact ⟨tu,full,silent,silent,silent⟩
  | edge a u tu full =>
    rw [zero,triangle,sub_zero]
    have ch := channelTU T a tu
    exact ⟨tu.submatrix Fin.succ id, full.comp Fin.succ (Fin.succ_injective _),ch,silent,ch⟩
  | pair a b u v tu full =>
    exact ⟨tu.submatrix (fun i : Fin k ↦ i.succ.succ) Sum.inl,
      (full.comp Fin.succ (Fin.succ_injective _)).comp Fin.succ (Fin.succ_injective _),
      readTriangle T a b tu⟩

private theorem readings (g : Given T a b u v) (hz : Circuit (null T) z) :
    |a ⬝ᵥ z| ≤ 1 ∧ |b ⬝ᵥ z| ≤ 1 ∧ |a ⬝ᵥ z - b ⬝ᵥ z| ≤ 1 := by
  obtain ⟨tu,_,ca,cb,cab⟩ := private_data g
  let x := fun i ↦ (z i : ℚ)
  have h : atom (dual (Cap.rowSpace T)) x := by
    rw [Cap.dual_rowSpace]
    exact circuitAtom T z hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h.2.1
  have le : |x j| ≤ 1 := by
    unfold x
    exact_mod_cast (TrimodularIP.Sites.UnitSpace.of_null tu).unit z hz j
  have unit (f : Form (Fin n)) (hf : channel (dual (Cap.rowSpace T)) f) : |f x| ≤ 1 := by
    rcases hf x h j hj with e | e
    · simp [e]
    exact e.trans_le le
  have obs (w : Fin n → ℤ) : observe w x = ((w ⬝ᵥ z : ℤ) : ℚ) := by
    simp [observe,x,dotProduct]
  have ha := unit _ ca
  have hb := unit _ cb
  have hd := unit _ cab
  simp only [LinearMap.sub_apply,obs] at ha hb hd
  exact_mod_cast And.intro ha (And.intro hb hd)

theorem endpoints (g : Given T a b u v) (hz : Circuit (null T) z) :
    ∃ i j : Fin 3, ∀ (c : Fin n → ℤ) (N : ℕ) (h : Fin 3 → ℤ),
      shift a b c N h ⬝ᵥ z = N * (c ⬝ᵥ z) + (h i - h j) := by
  obtain ⟨ha,hb,hd⟩ := readings g hz
  simp only [abs_le] at ha hb hd
  have opts :
      (a ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = 0) ∨ (a ⬝ᵥ z = 1 ∧ b ⬝ᵥ z = 0) ∨
      (a ⬝ᵥ z = -1 ∧ b ⬝ᵥ z = 0) ∨ (a ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = 1) ∨
      (a ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = -1) ∨ (a ⬝ᵥ z = 1 ∧ b ⬝ᵥ z = 1) ∨
      (a ⬝ᵥ z = -1 ∧ b ⬝ᵥ z = -1) := by omega
  simp only [shift,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rcases opts with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;> simp only [p,q]
  · exact ⟨0,0,fun _ _ _ ↦ by ring⟩
  · exact ⟨0,1,fun _ _ _ ↦ by ring⟩
  · exact ⟨1,0,fun _ _ _ ↦ by ring⟩
  · exact ⟨1,2,fun _ _ _ ↦ by ring⟩
  · exact ⟨2,1,fun _ _ _ ↦ by ring⟩
  · exact ⟨0,2,fun _ _ _ ↦ by ring⟩
  · exact ⟨2,0,fun _ _ _ ↦ by ring⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Removing the least layer leaves the remaining layers in order -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

variable {N : ℕ}

private theorem quotient {a b q : ℤ} (hb : 0 < b) (lo : q*b ≤ a) (hi : a < (q+1)*b) :
    a / b = q := by
  have h₁ := (Int.le_ediv_iff_mul_le hb).mpr lo
  have h₂ := mt (Int.le_ediv_iff_mul_le hb).mp hi.not_ge
  omega

private theorem tail_div (a : ℤ) (j : Fin N) :
    (a - a / ((N:ℤ)+1) + j.val) / N = (a + (j.val+1:ℤ)) / ((N:ℤ)+1) := by
  let q := a / ((N:ℤ)+1)
  have := j.isLt
  have pos : (0:ℤ) < N := by omega
  have pos' : (0:ℤ) < N+1 := by omega
  have lo : q * ((N:ℤ)+1) ≤ a := (Int.le_ediv_iff_mul_le pos').mp le_rfl
  have hi : a < (q+1) * ((N:ℤ)+1) :=
    lt_of_not_ge fun h ↦ (show ¬ q+1 ≤ q by omega) ((Int.le_ediv_iff_mul_le pos').mpr h)
  have range : (0:ℤ) ≤ j.val ∧ (j.val:ℤ) < N := by omega
  change (a - q + j.val) / (N:ℤ) = _
  by_cases h : a - q + j.val < (q+1) * N
  · exact (quotient pos (q := q) (by linarith) h).trans
      (quotient pos' (by linarith) (by linarith)).symm
  exact (quotient pos (q := q+1) (le_of_not_gt h) (by linarith)).trans
    (quotient pos' (by linarith) (by linarith)).symm

theorem layer_tail (h : Fin 3 → ℤ) (j : Fin N) :
    layer N (h - layer (N+1) h 0) j = layer (N+1) h j.succ := by
  funext i
  simpa [layer] using tail_div (h i) j

theorem layer_sum (h : Fin 3 → ℤ) (pos : 0 < N) : ∑ j, layer N h j = h := by
  induction N generalizing h with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero => ext; simp [layer]
    | succ N =>
      rw [Fin.sum_univ_succ]
      simp_rw [← layer_tail]
      rw [ih _ (Nat.succ_pos _),add_sub_cancel]

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.HeightsFrame

open Gain Matrix Terminals Module Cap Binary
open GroupConstrainedIP.MinorBounds

variable {n k q r : ℕ}

theorem realFull {A : Matrix (Fin r) (Fin n) ℤ}
    (h : LinearIndependent ℚ (overQ A).row) : LinearIndependent ℝ (realMatrix A).row := by
  obtain ⟨I,hi⟩ := (independent_iff_square (overQ A)ᵀ).mp h
  refine (independent_iff_square (realMatrix A)ᵀ).mpr ⟨I,?_⟩
  rw [← transpose_submatrix,det_transpose] at hi ⊢
  change ((A.submatrix id I).map fun a ↦ (a : ℚ)).det ≠ 0 at hi
  change ((A.submatrix id I).map fun a ↦ (a : ℝ)).det ≠ 0
  rw [← Int.cast_det,Int.cast_ne_zero] at hi ⊢
  exact hi

theorem dualMatrix {A : Matrix (Fin r) (Fin n) ℤ}
    (h : LinearIndependent ℚ (overQ A).row) :
    ∃ k, ∃ U : Matrix (Fin k) (Fin n) ℤ, Cap.rowSpace U = dual (Cap.rowSpace A) ∧
      ∀ x, realMatrix U *ᵥ x = 0 ↔ ∃ v, (realMatrix A)ᵀ *ᵥ v = x := by
  obtain ⟨U,hu⟩ := exists_presentation (dual (Cap.rowSpace A))
  have ha : Presents A (Cap.rowSpace A) := ⟨h,rfl⟩
  have eq : LinearMap.range (realMatrix A)ᵀ.mulVecLin =
      LinearMap.ker (realMatrix U).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨v,rfl⟩
      have orth : U * Aᵀ = 0 := by
        simpa using congrArg Matrix.transpose (ha.orthogonal hu)
      have orthR : realMatrix U * (realMatrix A)ᵀ = 0 := by
        rw [realMatrix,realMatrix, ← Matrix.transpose_map, ← Matrix.map_mul, orth]
        simp
      rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,orthR,zero_mulVec]
    have rank := LinearMap.finrank_range_add_finrank_ker (realMatrix U).mulVecLin
    rw [← Matrix.rank,rank_eq_finrank_span_row,finrank_span_eq_card (realFull hu.1),
      finrank_pi,Fintype.card_fin,Fintype.card_fin] at rank
    rw [range_mulVecLin,col_transpose,finrank_span_eq_card (realFull h),Fintype.card_fin]
    have card := ha.complementary_ranks hu
    rw [Fintype.card_fin] at card
    omega
  refine ⟨_, U, hu.2, fun x ↦ ?_⟩
  change x ∈ LinearMap.ker (realMatrix U).mulVecLin ↔ x ∈ LinearMap.range (realMatrix A)ᵀ.mulVecLin
  rw [eq]

theorem roundImage {A : Matrix (Fin r) (Fin n) ℤ}
    (h : LinearIndependent ℚ (overQ A).row) (tu : A.IsTotallyUnimodular)
    (v : Fin r → ℝ) (l u : Fin n → ℤ)
    (bx : Inside (realGain l) (realGain u) ((realMatrix A)ᵀ *ᵥ v)) :
    ∃ y : Fin n → ℤ, (∀ i, l i ≤ y i ∧ y i ≤ u i) ∧
      ∃ w, (realMatrix A)ᵀ *ᵥ w = realGain y := by
  obtain ⟨k,U,eq,ker⟩ := dualMatrix h
  have fit : rho (Cap.rowSpace U) ≤ 1 := by
    rw [eq,rho_dual]
    exact rho_le_iff.mpr (Binary.tu_lift tu).1
  obtain ⟨y,hy,bounds⟩ := (integralKernel U).mpr fit _ ((ker _).mpr ⟨v,rfl⟩)
  refine ⟨y,fun i ↦ ⟨?_,?_⟩,(ker _).mp ?_⟩
  · exact (Int.le_floor.mpr (bx i).1).trans (bounds i).1
  · exact (bounds i).2.trans (Int.ceil_le.mpr (bx i).2)
  rw [real_image,hy]
  simp [realGain,funext_iff]

variable {F : Frame n}

theorem full (h : F.Valid q) : LinearIndependent ℚ (overQ (stack F.P F.M)).row := by
  have swap : (overQ (stack F.P F.M)).row ∘ finSumFinEquiv =
      ((overQ F.P).fromRows (overQ F.M)).row := by
    funext i j
    change ((stack F.P F.M).submatrix finSumFinEquiv id |>.map (Int.castRingHom ℚ)) i j = _
    rw [StackedBound.reindex]
    cases i <;> rfl
  rw [← linearIndependent_equiv finSumFinEquiv,swap]
  exact h.independent

theorem split (F : Frame n) (v : Fin (F.t + F.f) → ℝ) :
    (realMatrix (stack F.P F.M))ᵀ *ᵥ v =
      (realMatrix F.P)ᵀ *ᵥ (v ∘ Fin.castAdd F.f) +
      (realMatrix F.M)ᵀ *ᵥ (v ∘ Fin.natAdd F.t) := by
  funext i
  rw [mulVec,dotProduct,Fin.sum_univ_add]
  simp only [realMatrix,stack,transpose_apply,Matrix.map_apply,Matrix.of_apply,
    Pi.add_apply,mulVec,dotProduct,Function.comp_apply]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℤ ↦ (x : ℝ) * v (j.castAdd F.f))
      (congrFun (Fin.append_left F.P F.M j) i)
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℤ ↦ (x : ℝ) * v (j.natAdd F.t))
    (congrFun (Fin.append_right F.P F.M j) i)

theorem join (F : Frame n) (a : Fin F.t → ℝ) (v : Fin F.f → ℝ) :
    (realMatrix (stack F.P F.M))ᵀ *ᵥ (Fin.append a v) =
      (realMatrix F.P)ᵀ *ᵥ a + (realMatrix F.M)ᵀ *ᵥ v := by
  rw [split, show Fin.append a v ∘ Fin.castAdd F.f = a from funext (Fin.append_left a v),
    show Fin.append a v ∘ Fin.natAdd F.t = v from funext (Fin.append_right a v)]

end GroupOptimization.DeltaModularIP.Shared.Terrain.HeightsFrame

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.HeightsFrame

open Gain Terminals Finset
open scoped Classical

variable {n q : ℕ} (F : Frame n)

abbrev Vertex := Option (Fin F.t × Bool)

def rev : Vertex F → Vertex F
  | none => none
  | some (v,b) => some (v,!b)

def tag (i : Fin n) (v : Fin F.t) := decide (v ∈ F.neg i)

def adj : Vertex F → Vertex F → Prop
  | some (v,b), some (w,c) => ∃ i, v ∈ F.sites i ∧ w ∈ F.sites i ∧
      (b = tag F i v ↔ c = tag F i w)
  | _, _ => False

def mirror : Mirror (Vertex F) where
  rev := rev F
  inv := by rintro (_ | ⟨v,b⟩) <;> simp [rev]
  adj := adj F
  symm := by
    rintro (_ | ⟨v,b⟩) (_ | ⟨w,c⟩) h <;> try exact False.elim h
    obtain ⟨i,hv,hw,h⟩ := h
    exact ⟨i,hw,hv,h.symm⟩
  flip := by
    rintro (_ | ⟨v,b⟩) (_ | ⟨w,c⟩) h <;> try exact False.elim h
    obtain ⟨i,hv,hw,h⟩ := h
    refine ⟨i,hv,hw,?_⟩
    simpa [Bool.not_eq_eq_eq_not, Bool.eq_not_iff] using not_congr h
  free := by
    rintro (_ | ⟨v,b⟩) w h
    · exact False.elim h
    simp [rev]

def sites (i : Fin n) : Vertex F → Prop
  | none => True
  | some (v,_) => v ∈ F.sites i

theorem clique (i : Fin n) (v w : Vertex F) (hv : sites F i v) (hw : sites F i w)
    (a : (mirror F).rev v ≠ v) (b : (mirror F).rev w ≠ w) :
    v = w ∨ v = (mirror F).rev w ∨ (mirror F).adj v w ∨ (mirror F).adj v ((mirror F).rev w) := by
  rcases v with _ | ⟨v,s⟩
  · exact False.elim (a rfl)
  rcases w with _ | ⟨w,t⟩
  · exact False.elim (b rfl)
  refine .inr (.inr ?_)
  by_cases h : s = tag F i v ↔ t = tag F i w
  · exact .inl ⟨i,hv,hw,h⟩
  refine .inr ⟨i,hv,hw,?_⟩
  cases t <;> cases ht : tag F i w <;> simp [ht] at h ⊢ <;> tauto

def project (X : Finset (Vertex F)) := univ.filter fun v ↦ some (v,false) ∈ X

private theorem color {X : Finset (Vertex F)} (st : (mirror F).Stable X)
    {η : Fin F.t → ℤ}
    (law : ∀ i, ∀ v ∈ project F X, ∀ w ∈ project F X, v ∈ F.sites i → w ∈ F.sites i →
      η v * F.signs i v = η w * F.signs i w)
    {k : ℕ} {v w : Vertex F} (p : (mirror F).Walk X k v w) :
    v ∈ X ∧ (v.map (fun a ↦ if a.2 then -η a.1 else η a.1)) =
      (w.map (fun a ↦ if a.2 then -η a.1 else η a.1)) := by
  have mem {v : Fin F.t} {s : Bool} (h : some (v,s) ∈ X) : v ∈ project F X := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases s
    · exact h
    exact st _ h
  induction p with
  | here h => exact ⟨h,rfl⟩
  | @step k u v w hu edge _ ih =>
    refine ⟨hu, Eq.trans ?_ ih.2⟩
    rcases u with _ | ⟨u,s⟩
    · exact False.elim edge
    rcases v with _ | ⟨v,t⟩
    · exact False.elim edge
    obtain ⟨i,a,b,h⟩ := edge
    have eq := law i u (mem hu) v (mem ih.1) a b
    cases s <;> cases t <;> by_cases l : u ∈ F.neg i <;> by_cases r : v ∈ F.neg i <;>
      simp [tag,Frame.signs,l,r] at h eq ⊢ <;> omega

private theorem unbalanced {X : Finset (Vertex F)} (st : (mirror F).Stable X)
    (bad : (mirror F).Bad X) : ¬ F.balanced (project F X) := by
  rintro ⟨η,sgn,law⟩
  obtain ⟨_,v,ne,k,_,p⟩ := bad
  obtain ⟨_,eq⟩ := color F st law p
  rcases v with _ | ⟨v,b⟩
  · exact ne rfl
  have h := sgn v
  have nz : η v ≠ 0 := abs_pos.mp (by rw [h]; decide)
  cases b <;> simp [mirror,rev] at eq <;> apply nz <;> linarith

theorem pack (h : F.Valid q) : (mirror F).Pack univ q := by
  intro A good apart
  let e := A.equivFin.symm
  apply h.bound (fun j ↦ project F (e j))
  · intro i j ne
    have dis := apart _ (e i).property _ (e j).property (fun eq ↦ ne
      (e.injective (Subtype.ext eq)))
    exact disjoint_left.mpr fun v hi hj ↦ disjoint_left.mp dis
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro i
  exact unbalanced F (good _ (e i).property).2.1 (good _ (e i).property).2.2

end GroupOptimization.DeltaModularIP.Shared.Terrain.HeightsFrame

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.HeightsFrame

open Gain Terminals Circuits Matrix Function
open scoped Classical

variable {n q : ℕ} (F : Frame n)

def coord (p : Vertex F → ℝ) (v : Fin F.t) := p (some (v,false))

def signed (i : Fin n) : Vertex F → Prop
  | none => True
  | some (v,b) => v ∈ F.sites i ∧ b = tag F i v

structure Test where
  z : Fin n → ℤ
  circ : Circuit (null F.M) z
  block : Fin n
  supp : ∀ i ∉ F.S block, z i = 0
  a : Vertex F
  b : Vertex F
  left : signed F block a
  right : signed F block b
  read : ∀ p : Vertex F → ℝ, (∀ v, p (rev F v) = -p v) →
    realGain (F.P *ᵥ z) ⬝ᵥ coord F p = p a - p b

variable {F}

private theorem localBlock (h : F.Valid q) {z} (circ : Circuit (null F.M) z) :
    ∃ i, ∀ j ∉ F.S i, z j = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (realVec_eq_zero.not.mp circ.elementary.ne)
  obtain ⟨i,hi,_⟩ := h.partition j
  let w := fun k ↦ if k ∈ F.S i then z k else 0
  have nz : w ≠ 0 := fun e ↦ hj (by simpa [w,hi] using congrFun e j)
  have ker : F.M *ᵥ w = 0 := by
    funext r
    obtain ⟨d,hd⟩ := h.privateRows r
    by_cases e : d = i
    · subst d
      refine Eq.trans ?_ (congrFun (mem_null.mp circ.elementary.mem) r)
      change ∑ k, F.M r k * w k = ∑ k, F.M r k * z k
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases s : k ∈ F.S i
      · simp [w,s]
      simp [hd k s]
    change ∑ k, F.M r k * w k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases s : k ∈ F.S i
    · have miss : k ∉ F.S d := fun t ↦ e ((h.partition k).unique t s)
      simp [hd k miss]
    simp [w,s]
  have sub : support (realVec w) ⊆ support (realVec z) := by
    rw [support_realVec,support_realVec]
    intro k hk e
    exact hk (by simp [w,e])
  have same := circ.elementary.minimal _ (mem_null.mpr ker) (realVec_eq_zero.not.mpr nz) sub
  rw [support_realVec,support_realVec] at same
  refine ⟨i,fun k hk ↦ ?_⟩
  by_contra ne
  exact (show w k ≠ 0 from same.symm.subset ne) (ite_eq_right hk)

theorem zero {p : Vertex F → ℝ} (odd : ∀ v, p (rev F v) = -p v) : p none = 0 := by
  have h : p none = -p none := odd none
  linarith

private theorem endpoint {i : Fin n} {x : Fin F.t → ℤ} (hx : x ∈ F.terminals i) :
    ∃ a, signed F i a ∧ ∀ p : Vertex F → ℝ, (∀ v, p (rev F v) = -p v) →
      realGain x ⬝ᵥ coord F p = p a := by
  rcases hx with rfl | ⟨v,hv,rfl⟩
  · refine ⟨none,trivial,fun p odd ↦ ?_⟩
    simp [zero odd,realGain,dotProduct]
  refine ⟨some (v,tag F i v),⟨hv,rfl⟩,fun p odd ↦ ?_⟩
  have eq : realGain (F.site i v) ⬝ᵥ coord F p = (F.signs i v : ℝ) * coord F p v := by
    simp [realGain,dotProduct,Frame.site]
  rw [eq]
  by_cases h : v ∈ F.neg i
  · have e : p (some (v,true)) = -p (some (v,false)) := odd (some (v,false))
    simp [tag,h,Frame.signs,coord,e]
  simp [tag,h,Frame.signs,coord]

theorem hasTest (h : F.Valid q) {z} (circ : Circuit (null F.M) z) :
    ∃ j : Test F, j.z = z := by
  obtain ⟨i,sub⟩ := localBlock h circ
  obtain ⟨x,hx,y,hy,eq⟩ := h.exports i z circ sub
  obtain ⟨a,ha,va⟩ := endpoint hx
  obtain ⟨b,hb,vb⟩ := endpoint hy
  refine ⟨⟨z,circ,i,sub,a,b,ha,hb,fun p odd ↦ ?_⟩,rfl⟩
  have expand : realGain (x - y) = realGain x - realGain y := by
    ext j
    simp [realGain]
  rw [eq,expand,sub_dotProduct,va p odd,vb p odd]

def atlas (h : F.Valid q) : Atlas n where
  I := Fin n
  J := Test F
  V := Vertex F
  G := mirror F
  owner i := (h.partition i).choose
  block := Test.block
  left := Test.a
  right := Test.b
  z := Test.z
  sites := sites F

private theorem atSite {i : Fin n} {v : Vertex F} (s : signed F i v) : sites F i v := by
  rcases v with _ | ⟨v,b⟩
  · trivial
  exact s.1

private theorem active {i : Fin n} {v : Vertex F} (s : signed F i v)
    (ne : rev F v ≠ v) : ∃ t ∈ F.sites i, v = some (t,tag F i t) := by
  rcases v with _ | ⟨v,b⟩
  · exact (ne rfl).elim
  exact ⟨v,s.1,by rw [s.2]⟩

theorem localTests (h : F.Valid q) : (atlas h).Local where
  unit j := (TrimodularIP.Sites.UnitSpace.of_null h.tu).unit j.z j.circ
  support j i ne := (h.partition i).unique (h.partition i).choose_spec.1
    (by_contra fun e ↦ ne (j.supp i e))
  ends j := ⟨atSite j.left,atSite j.right⟩
  link j a b := by
    obtain ⟨v,hv,left⟩ := active j.left a
    obtain ⟨w,hw,right⟩ := active j.right b
    change j.a = j.b ∨ adj F j.a j.b
    rw [left,right]
    exact .inr ⟨j.block,hv,hw,iff_of_true rfl rfl⟩
  clique := clique F

end GroupOptimization.DeltaModularIP.Shared.Terrain.HeightsFrame

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Gain Terminals Matrix Circuits

namespace HeightsFrame

variable {n q : ℕ} {F : Frame n} (h : F.Valid q)

def shift (F : Frame n) (p : Vertex F → ℝ) := (realMatrix F.P)ᵀ *ᵥ coord F p

theorem value (p : Vertex F → ℝ) (odd : (atlas h).Odd p) (j : Test F) :
    (atlas h).value j p = realGain j.z ⬝ᵥ shift F p := by
  change p j.a - p j.b = realGain j.z ⬝ᵥ (realMatrix F.P)ᵀ *ᵥ coord F p
  rw [dotProduct_mulVec,vecMul_transpose,real_image]
  exact (j.read p odd).symm

theorem passes {l u : Fin n → ℝ} {p : Vertex F → ℝ}
    (box : ∀ i, l i ≤ u i) (odd : (atlas h).Odd p) (pass : (atlas h).Passes l u p) :
    ∃ v, Inside l u (shift F p + (realMatrix F.M)ᵀ *ᵥ v) := by
  apply circuitIntervals F.M _ l u box
  intro z hz
  obtain ⟨j,rfl⟩ := hasTest h hz
  obtain ⟨x,hx,eq⟩ := pass j
  exact ⟨x,hx,eq.trans (value h p odd j)⟩

theorem realizes {p : Vertex F → ℝ} (odd : (atlas h).Odd p) (v : Fin F.f → ℝ) :
    (atlas h).Realizes (shift F p + (realMatrix F.M)ᵀ *ᵥ v) p := by
  refine ⟨odd,fun j ↦ ?_⟩
  have eq : realMatrix F.M *ᵥ realGain j.z = 0 := j.circ.elementary.mem
  change realGain j.z ⬝ᵥ (shift F p + (realMatrix F.M)ᵀ *ᵥ v) = _
  rw [value h p odd j,dotProduct_add,dotProduct_mulVec,vecMul_transpose,eq,zero_dotProduct,add_zero]

theorem vector {x : Fin n → ℝ} {p : Vertex F → ℝ} (hx : (atlas h).Realizes x p) :
    ∃ v : Fin F.f → ℝ, (realMatrix (stack F.P F.M))ᵀ *ᵥ (Fin.append (coord F p) v) = x := by
  have pass : (atlas h).Passes x x p := fun j ↦ ⟨x,fun _ ↦ ⟨le_rfl,le_rfl⟩,hx.2 j⟩
  obtain ⟨v,hv⟩ := passes h (fun _ ↦ le_rfl) hx.1 pass
  refine ⟨v, ?_⟩
  rw [join]
  exact funext fun i ↦ le_antisymm (hv i).2 (hv i).1

theorem unique {x : Fin n → ℝ} {p p' : Vertex F → ℝ}
    (hp : (atlas h).Realizes x p) (hp' : (atlas h).Realizes x p') : p = p' := by
  obtain ⟨v,hv⟩ := vector h hp
  obtain ⟨w,hw⟩ := vector h hp'
  have inj : Function.Injective (realMatrix (stack F.P F.M))ᵀ.mulVec :=
    mulVec_injective_iff.mpr (realFull (full h))
  have eq := inj (hv.trans hw.symm)
  have same (i) : p (some (i,false)) = p' (some (i,false)) :=
    (Fin.append_left _ v i).symm.trans ((congrFun eq (i.castAdd _)).trans (Fin.append_left _ w i))
  funext j
  rcases j with _ | ⟨i,_ | _⟩
  · exact (zero (F := F) hp.1).trans (zero (F := F) hp'.1).symm
  · exact same i
  exact (hp.1 (some (i,false))).trans ((congrArg Neg.neg (same i)).trans
    (hp'.1 (some (i,false))).symm)

theorem lattice (l u : Fin n → ℤ) (p : Vertex F → ℝ) (box : ∀ i, l i ≤ u i)
    (odd : (atlas h).Odd p) (int : (atlas h).Integral p)
    (pass : (atlas h).Passes (realGain l) (realGain u) p) :
    ∃ x : Fin n → ℤ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ (atlas h).Realizes (realGain x) p := by
  obtain ⟨v,hv⟩ := passes h (fun i ↦ Int.cast_le.mpr (box i)) odd pass
  choose a ha using fun i ↦ int (some (i,false))
  let b := F.Pᵀ *ᵥ a
  have hb : shift F p = realGain b := by
    have ec : coord F p = realGain a := funext ha
    rw [shift,ec]
    exact real_image F.Pᵀ a
  have bx : Inside (realGain (l - b)) (realGain (u - b)) ((realMatrix F.M)ᵀ *ᵥ v) := by
    rw [hb] at hv
    intro i
    have bd := hv i
    simp only [realGain, Pi.sub_apply,Int.cast_sub,Pi.add_apply] at bd ⊢
    constructor <;> linarith
  have rank : LinearIndependent ℚ (overQ F.M).row :=
    h.independent.comp Sum.inr Sum.inr_injective
  obtain ⟨y,hy,w,hw⟩ := roundImage rank h.tu v _ _ bx
  refine ⟨b + y,fun i ↦ ?_,?_⟩
  · have bd := hy i
    simp only [Pi.sub_apply,Pi.add_apply] at bd ⊢
    omega
  have res := realizes h odd w
  rw [hb,hw] at res
  rwa [show realGain (b+y) = realGain b + realGain y by ext; simp [realGain]]

theorem valid : (atlas h).Valid where
  toLocal := localTests h
  unique _ _ _ hp hq := unique h hp hq
  lift _ _ _ box odd pass := by
    obtain ⟨v,hv⟩ := passes h box odd pass
    exact ⟨_,hv,realizes h odd v⟩
  lattice := lattice h

theorem existsRealized (x : Fin n → ℝ) :
    (∃ v, (realMatrix (stack F.P F.M))ᵀ *ᵥ v = x) ↔ ∃ p, (atlas h).Realizes x p := by
  constructor
  · rintro ⟨v,rfl⟩
    let a := v ∘ Fin.castAdd F.f
    let p : Vertex F → ℝ := fun u ↦ match u with
      | none => 0
      | some (i,b) => if b then -a i else a i
    have odd : (atlas h).Odd p := by
      rintro (_ | ⟨i,_ | _⟩) <;> simp [p,atlas,mirror,rev]
    rw [split]
    exact ⟨p,realizes h odd (v ∘ Fin.natAdd F.t)⟩
  rintro ⟨p,hp⟩
  obtain ⟨v,hv⟩ := vector h hp
  exact ⟨_,hv⟩

end HeightsFrame

open HeightsFrame

theorem display :
    open Finset Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ {q n : ℕ} (F : Terminals.Frame n), F.Valid q →
      views q none n (Binary.dual F.space) := by
  intro q n F h
  obtain ⟨k,U,eq,ker⟩ := dualMatrix (full h)
  refine ⟨k,U,atlas h,?_,valid h,fun x _ ↦ (ker x).trans (existsRealized h x),pack F h,
    fun _ he ↦ by cases he⟩
  rw [eq,Complement.stack_space,sup_comm]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Interpolation of a linear reading in a real box -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Matrix Gain

theorem interpolate :
    open Finset Module Function in
    open GroupOptimization.DeltaModularIP.Shared.Flow in
    open scoped Classical in
    ∀ {n : ℕ} (z : Fin n → ℤ) (l u : Fin n → ℝ) (a b c : ℝ),
      Achieves z l u a → Achieves z l u b → a ≤ c → c ≤ b → Achieves z l u c := by
  intro n z l u a b c ha hb ac cb
  rcases ac.eq_or_lt with rfl|lt
  · exact ha
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  have pos : 0 < b-a := sub_pos.mpr (lt.trans_le cb)
  let t := (c-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ac) pos.le
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one pos).mpr (by linarith))
  refine ⟨(1-t) • x + t • y,?_,?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hx i).1 hs,mul_le_mul_of_nonneg_left (hy i).1 ht]
    linarith [mul_le_mul_of_nonneg_left (hx i).2 hs,mul_le_mul_of_nonneg_left (hy i).2 ht]
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,ex,ey,smul_eq_mul,smul_eq_mul]
  have eq : t*(b-a) = c-a := div_mul_cancel₀ _ pos.ne'
  linarith

end GroupOptimization.DeltaModularIP.Shared.Terrain

/-! # Reading a height presentation in any basis of the equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Gain

theorem view_of_fit {n k q : ℕ} {H : Option ℕ} {U : Matrix (Fin k) (Fin n) ℤ}
    (fit : Fits (views q H) U) :
    ∃ D : Atlas n, D.Valid ∧ D.Presents U univ ∧ D.G.Pack univ q ∧
      ∀ h, H = some h → D.Bounded univ h := by
  obtain ⟨_,T,D,eq,valid,pres,pack,bound⟩ := fit
  refine ⟨D,valid,fun x hx ↦ ?_,pack,bound⟩
  rw [← pres x hx]
  exact ⟨real_kernel_mono eq.le,real_kernel_mono eq.ge⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain
