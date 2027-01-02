import GroupOptimization.DeltaModularIP.Shared.Actual.Convert
import GroupOptimization.DeltaModularIP.Shared.Normal.NormalizeCode
import GroupOptimization.DeltaModularIP.Shared.OddChart.Properties
import Mathlib.Data.Nat.Factorization.Basic

/-! # Bounded descent to a chart with odd denominators -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n D : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    {i : Fin r} {j : Fin n}

def chart (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :=
  ((overQ H).submatrix id I)⁻¹ * overQ H

def valid (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :=
  ((overQ H).submatrix id I).det ≠ 0

def cost (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :=
  (normalized H I).factorization 2

def bad (q : ℚ) := 2 ∣ q.den

def ready (A : Matrix (Fin r) (Fin n) ℚ) := ∀ i j, ¬ bad (A i j)

def bit (q : ℚ) := q.num % 2

def reduce (A : Matrix (Fin r) (Fin n) ℚ) := A.map bit

end GroupOptimization.DeltaModularIP.Shared.OddPivot

end

/-! # Deterministic pivot search and its fixed value table -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n D : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    {i : Fin r} {j : Fin n}

def values (D : ℕ) : Finset ℚ :=
  ((Icc (-(D : ℤ)) D) ×ˢ range (D+1)).image (fun t ↦ (t.1 : ℚ) / t.2)

def options (A : Matrix (Fin r) (Fin n) ℚ) (i : Fin r) : Finset (Fin n) :=
  {j | bad (A i j)}

def rows (A : Matrix (Fin r) (Fin n) ℚ) : Finset (Fin r) :=
  {i | (options A i).Nonempty}

def advance (A : Matrix (Fin r) (Fin n) ℚ) (I : Fin r → Fin n) (i : Fin r) :=
  if i ∈ StarCode.step ∅ (rows A) then ForestCode.prefer (I i) (options A i) else I i

def search (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) : ℕ → Fin r → Fin n
  | 0 => I
  | t+1 => let J := search H I t; advance (chart H J) J

end GroupOptimization.DeltaModularIP.Shared.OddPivot

end

/-! # Computing the successive pivot lists at fixed cap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n D : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    {i : Fin r} {j : Fin n}

def indices (I : Fin r → Fin n) := Value.vec r fun i ↦ .idx (I i).val

def matrix (A : Matrix (Fin r) (Fin n) ℚ) := Value.vec r fun i ↦ .rats (A i)

end GroupOptimization.DeltaModularIP.Shared.OddPivot

end

/-! # Computing a rational and a binary basis on the same columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n D : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    {i : Fin r} {j : Fin n}

def input (H : Matrix (Fin r) (Fin n) ℤ) :=
  Value.pair (.idx n) (.integerMatrix H)

def result (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :=
  let A := chart H I
  Value.pair (indices I) (.pair (matrix A) (.integerMatrix (reduce A)))

structure Certified (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) : Prop where
  validPivot : valid H I
  oddMinor : ¬ 2 ∣ normalized H I
  oddDen : ready (chart H I)
  identity : (chart H I).submatrix id I = 1
  binaryIdentity : (reduce (chart H I)).submatrix id I = 1
  span : Binary.rowSpace (reduce (chart H I)) = modTwo (Cap.rowSpace H)
  full : LinearIndependent (ZMod 2) ((reduce (chart H I)).map (Int.castRingHom (ZMod 2))).row

def correct (H : Matrix (Fin r) (Fin n) ℤ) (z : Value) :=
  ∃ I, Certified H I ∧ z = result H I

end GroupOptimization.DeltaModularIP.Shared.OddPivot

end

/-! # Ratios of normalized minors in a rational pivot chart -/

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Matrix Cap GroupConstrainedIP

variable {r n : ℕ}

private theorem cast_minor (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :
    ((H.submatrix id I).det : ℚ) = ((overQ H).submatrix id I).det :=
  Int.cast_det _

theorem valid_iff (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :
    valid H I ↔ normalized H I ≠ 0 := by
  rw [valid,← cast_minor,Int.cast_ne_zero,normalized_ne_zero_iff,magnitude,Int.natAbs_ne_zero]

private theorem replacement (M : Matrix (Fin r) (Fin n) ℚ) (I : Fin r → Fin n)
    (i : Fin r) (j : Fin n) :
    ((M.submatrix id I).adjugate * M) i j =
      (M.submatrix id (Function.update I i j)).det := by
  let B := M.submatrix id I
  have he : B.updateCol i (M.col j) = M.submatrix id (Function.update I i j) := by
    ext k l
    simp only [updateCol_apply,B,submatrix_apply,Function.update_apply,id_eq,col_apply]
    split <;> rfl
  change (B.adjugate *ᵥ M.col j) i = _
  rw [← cramer_eq_adjugate_mulVec,cramer_apply,he]

theorem ratio :
    open Finset Module Binary Function Saturation in
    open GroupSFM GroupSFM.Machine in
    open scoped Classical in
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
      normalized H I ≠ 0 ∧ ∀ (i : Fin r) (j : Fin n),
        let q := chart H I i j
        normalized H I * q.num.natAbs = normalized H (update I i j) * q.den := by
  intro r n H I ok
  have nz := (valid_iff H I).mp ok
  refine ⟨nz,?_⟩
  intro i j
  let q := chart H I i j
  let J := Function.update I i j
  have rat : ((H.submatrix id I).det : ℚ) * q = (H.submatrix id J).det := by
    unfold q J
    rw [cast_minor,cast_minor,chart,inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,
      Matrix.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ ok,one_mul,replacement]
  have den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have num : (q.num : ℚ) = q * q.den := (div_eq_iff den).mp (Rat.num_div_den q)
  have integral : (H.submatrix id I).det * q.num = (H.submatrix id J).det * (q.den : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,num,← mul_assoc,rat]
  have mag : magnitude H I ≠ 0 := (normalized_ne_zero_iff H I).mp nz
  have pos : 0 < content H := Nat.pos_of_ne_zero
    (left_ne_zero_of_mul (show content H * normalized H I ≠ 0 by
      rwa [content_mul_normalized]))
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [← mul_assoc,← mul_assoc,content_mul_normalized,content_mul_normalized]
  simpa only [magnitude,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs integral

end GroupOptimization.DeltaModularIP.Shared.OddPivot

/-! # The finite table of all possible pivot readings -/

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Finset Matrix Cap GroupConstrainedIP

theorem full_of_valid {r n : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    (v : valid H I) : LinearIndependent ℚ (overQ H).row := by
  refine (MinorBounds.independent_iff_square (overQ H)ᵀ).mpr ⟨I,?_⟩
  rw [← transpose_submatrix,det_transpose]
  exact v

theorem values_ok :
    open Module Binary Function Saturation in
    open GroupSFM GroupSFM.Machine in
    open scoped Classical in
    ∀ {r n D : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
      rho (Cap.rowSpace H) ≤ D → ∀ i j, chart H I i j ∈ values D := by
  intro r n D H I v cap i j
  have pres : Presents H (Cap.rowSpace H) := ⟨full_of_valid v,rfl⟩
  have bound := pres.atMost_iff.mp (rho_le_iff.mp cap)
  obtain ⟨nz,ratios⟩ := ratio H I v
  let q := chart H I i j
  let J := Function.update I i j
  have eq : normalized H I * q.num.natAbs = normalized H J * q.den := ratios i j
  have div : q.den ∣ normalized H I := by
    apply q.reduced.symm.dvd_of_dvd_mul_right
    rw [eq]
    exact dvd_mul_left _ _
  have den := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div
  have num : q.num.natAbs ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero nz)
    rw [eq,mul_comm (normalized H J)]
    exact Nat.mul_le_mul den (bound J)
  refine mem_image.mpr ⟨(q.num,q.den),mem_product.mpr ⟨mem_Icc.mpr ?_,
    mem_range.mpr (Nat.lt_succ_of_le (den.trans (bound I)))⟩,Rat.num_div_den q⟩
  dsimp
  omega

end GroupOptimization.DeltaModularIP.Shared.OddPivot

/-! # Reducing a rational coordinate chart with odd denominators -/

namespace GroupOptimization.DeltaModularIP.Shared.OddPivot

open Finset Matrix Module Cap Saturation GroupConstrainedIP
open scoped Classical

variable {r n : ℕ}

private theorem den_one (q : ℚ) (hq : ¬ bad q) : (q.den : ZMod 2) = 1 := by
  apply (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1)
  intro zero
  apply hq
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (q.den : ℤ) 2).mp (by simpa using zero)
  exact_mod_cast dvd

private theorem reduce_row {L : Submodule ℚ (Fin n → ℚ)} (q : Fin n → ℚ)
    (mem : q ∈ L) (odd : ∀ j, ¬ bad (q j)) :
    (fun j ↦ (bit (q j) : ZMod 2)) ∈ modTwo L := by
  let d := fun j ↦ (q j).den
  let c := fun j ↦ ∏ t ∈ univ.erase j, d t
  let z := fun j ↦ (q j).num * (c j : ℤ)
  have clear : (fun j ↦ (z j : ℚ)) = ((∏ t, d t : ℕ) : ℚ) • q := by
    funext j
    have factor : ∏ t, d t = d j * c j :=
      (mul_prod_erase univ d (mem_univ j)).symm
    simp only [z,Pi.smul_apply,smul_eq_mul,factor,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    rw [mul_comm (d j : ℚ),mul_assoc,mul_comm (d j : ℚ),Rat.mul_den_eq_num,mul_comm]
  refine mem_modTwo.mpr ⟨z,clear.symm ▸ L.smul_mem _ mem,?_⟩
  funext j
  have one : (c j : ZMod 2) = 1 := by
    rw [show c j = ∏ t ∈ univ.erase j, d t from rfl,Nat.cast_prod]
    exact prod_eq_one fun t _ ↦ den_one _ (odd t)
  have two : (2 : ZMod 2) = 0 := by decide
  simp [z,one,bit,Int.emod_def,two]

theorem reduce_ok :
    open Binary Function in
    open GroupSFM GroupSFM.Machine in
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n),
      valid H I → ready (chart H I) →
      (chart H I).submatrix id I = 1 ∧
      (reduce (chart H I)).submatrix id I = 1 ∧
      Binary.rowSpace (reduce (chart H I)) = modTwo (Cap.rowSpace H) ∧
      LinearIndependent (ZMod 2) ((reduce (chart H I)).map (Int.castRingHom (ZMod 2))).row ∧
      ¬ 2 ∣ normalized H I := by
  intro r n H I validH odd
  have pres : Presents H (Cap.rowSpace H) := by
    refine ⟨(MinorBounds.independent_iff_square (overQ H)ᵀ).mpr ⟨I,?_⟩,rfl⟩
    rw [← transpose_submatrix,det_transpose]
    exact validH
  have base : (chart H I).submatrix id I = 1 := by
    rw [chart,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr validH)
  let B := reduce (chart H I)
  have units : B.submatrix id I = 1 := by
    ext i j
    change bit ((chart H I).submatrix id I i j) = _
    rw [base,Matrix.one_apply,Matrix.one_apply]
    split <;> decide
  have contentOdd : ¬ 2 ∣ content B := by
    intro dvd
    have := dvd.trans (content_dvd B I)
    simp [magnitude,units] at this
  have indep := binary_independent_of_odd_content contentOdd
  have eq : Binary.rowSpace B = modTwo (Cap.rowSpace H) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine reduce_row ((chart H I).row i) ?_ (odd i)
      rw [rowSpace_eq_range]
      exact ⟨((overQ H).submatrix id I)⁻¹ i,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
    rw [Binary.rowSpace,finrank_span_eq_card indep,Fintype.card_fin,finrank_modTwo,pres.dim]
  refine ⟨base,units,eq,indep,(odd_normalized_iff_binary_basis pres I).mpr ?_⟩
  rw [← eq]
  apply OddChart.read_onto_of_rows
  intro i
  refine ⟨_,Submodule.subset_span ⟨i,rfl⟩,fun j ↦ ?_⟩
  change ((B.submatrix id I i j : ℤ) : ZMod 2) = _
  rw [units,Matrix.one_apply]
  split <;> simp

end GroupOptimization.DeltaModularIP.Shared.OddPivot
