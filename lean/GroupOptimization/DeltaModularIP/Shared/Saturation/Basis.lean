import GroupOptimization.DeltaModularIP.Shared.Binary.Projection
import GroupOptimization.DeltaModularIP.Shared.Cap.Bounds
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.RingTheory.Localization.Module

/-!
# Saturated reduction of rational coordinate spaces

The reduction uses every integral point of the
rational space. The integer span of a supplied row basis may be too small.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

variable {ι : Type}

/-- The full lattice of integral points of a rational coordinate space. -/
def integralPoints (L : Submodule ℚ (ι → ℚ)) : Submodule ℤ (ι → ℤ) where
  carrier := {z | (fun i => (z i : ℚ)) ∈ L}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
    exact L.zero_mem
  add_mem' := by
    intro x y hx hy
    simpa [Pi.add_def] using L.add_mem hx hy
  smul_mem' := by
    intro a x hx
    simpa [Pi.smul_def] using L.smul_mem (a : ℚ) hx

/-- The binary space of reductions of all integral points of `L`. -/
def modTwo (L : Submodule ℚ (ι → ℚ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {x | ∃ z ∈ integralPoints L, (fun i => (z i : ZMod 2)) = x}
  zero_mem' := ⟨0, (integralPoints L).zero_mem, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, (integralPoints L).add_mem hx hy, by ext; simp⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨b • x, (integralPoints L).smul_mem b hx, by ext; simp⟩

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Rational and binary bases of a saturated lattice

A basis of the integral points gives bases over both fields, by localization
and by quotienting by twice the lattice. The latter works because an integral
point with even coordinates has its half in the same lattice.
-/

set_option autoImplicit false

open Module nonZeroDivisors

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

variable {ι κ : Type} {L : Submodule ℚ (ι → ℚ)}

@[simp] theorem mem_integralPoints {z : ι → ℤ} :
    z ∈ integralPoints L ↔ (fun i => (z i : ℚ)) ∈ L := Iff.rfl

theorem mem_modTwo {x : ι → ZMod 2} :
    x ∈ modTwo L ↔ ∃ z : ι → ℤ, (fun i => (z i : ℚ)) ∈ L ∧ (fun i => (z i : ZMod 2)) = x :=
  Iff.rfl

theorem modTwo_mono {L' : Submodule ℚ (ι → ℚ)} (h : L ≤ L') : modTwo L ≤ modTwo L' := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, h hz, rfl⟩

/-- Saturation under division by a nonzero integer. -/
theorem smul_mem_integralPoints_iff {n : ℤ} (hn : n ≠ 0) {z : ι → ℤ} :
    n • z ∈ integralPoints L ↔ z ∈ integralPoints L := by
  have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  simpa [Pi.smul_def] using (L.smul_mem_iff (x := fun i => (z i : ℚ)) hn')

variable (L)

/-- The integral lattice embeds into the rational space. -/
def toRational : integralPoints L →ₗ[ℤ] L where
  toFun z := ⟨fun i => (z.val i : ℚ), z.property⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem toRational_apply (z : integralPoints L) (i : ι) :
    (toRational L z).val i = (z.val i : ℚ) := rfl

theorem toRational_injective : Function.Injective (toRational L) := by
  intro z w h
  ext i
  exact Int.cast_injective (α := ℚ) (congrArg (fun x : L => x.val i) h)

/-- Clearing the denominators of all coordinates identifies the localization. -/
instance [Fintype ι] : IsLocalizedModule ℤ⁰ (toRational L) where
  map_units := (isLocalizedModule_id ℤ⁰ L ℚ).map_units
  surj x := by
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ x.val
    choose z hz using hs
    have heq : (fun i => (z i : ℚ)) = (s : ℤ) • x.val := by
      ext i
      simpa using hz i
    have hmem : z ∈ integralPoints L := by
      rw [mem_integralPoints, heq]
      exact (L.restrictScalars ℤ).smul_mem _ x.property
    exact ⟨(⟨z, hmem⟩, s), Subtype.ext heq.symm⟩
  exists_of_eq h := ⟨1, congrArg (fun z => (1 : ℤ⁰) • z) (toRational_injective L h)⟩

/-- The reduction map onto the binary space. -/
def reduce : integralPoints L →+ modTwo L where
  toFun z := ⟨fun i => (z.val i : ZMod 2), z.val, z.property, rfl⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem reduce_apply (z : integralPoints L) (i : ι) :
    (reduce L z).val i = (z.val i : ZMod 2) := rfl

theorem reduce_surjective : Function.Surjective (reduce L) := by
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

set_option synthInstance.maxHeartbeats 80000 in
theorem reduce_eq_zero_iff (z : integralPoints L) :
    reduce L z = 0 ↔ ∃ w : integralPoints L, (2 : ℤ) • w = z := by
  constructor
  · intro h
    have hd (i : ι) : (2 : ℤ) ∣ z.val i := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (z.val i) 2).mp
        (congrArg (fun x : modTwo L => x.val i) h)
    choose w hw using hd
    have heq : (2 : ℤ) • w = z.val := by
      ext i
      exact (hw i).symm
    have hmem : w ∈ integralPoints L :=
      (smul_mem_integralPoints_iff (by decide : (2 : ℤ) ≠ 0)).mp (heq.symm ▸ z.property)
    exact ⟨⟨w, hmem⟩, Subtype.ext heq⟩
  · rintro ⟨w, rfl⟩
    ext i
    simp [show (2 : ZMod 2) = 0 by decide]

/-- The canonical identification of the lattice modulo twice itself with its
coordinatewise reduction. -/
noncomputable def modTwoEquiv : ModN (integralPoints L) 2 ≃ₗ[ZMod 2] modTwo L := by
  let f : ModN (integralPoints L) 2 →ₗ[ZMod 2] modTwo L :=
    ModN.liftEquiv'.symm ⟨reduce L, by
      intro z
      simp [← Nat.cast_smul_eq_nsmul (ZMod 2), show (2 : ZMod 2) = 0 by decide]⟩
  have hf (z : integralPoints L) : f (ModN.mkQ 2 z) = reduce L z := rfl
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := (LinearMap.range (LinearMap.lsmul ℤ (integralPoints L) 2)).mkQ_surjective x
    change reduce L z = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (reduce_eq_zero_iff L z).mp hx
  · intro x
    obtain ⟨z, rfl⟩ := reduce_surjective L x
    exact ⟨ModN.mkQ 2 z, hf z⟩

@[simp] theorem modTwoEquiv_mkQ (z : integralPoints L) :
    modTwoEquiv L (ModN.mkQ 2 z) = reduce L z := rfl

variable {L}

/-- Any integral lattice basis reduces to a basis of the binary space. -/
noncomputable def binaryBasis (b : Basis κ ℤ (integralPoints L)) : Basis κ (ZMod 2) (modTwo L) :=
  (ModN.basis b).map (modTwoEquiv L)

@[simp] theorem binaryBasis_apply (b : Basis κ ℤ (integralPoints L)) (i : κ) :
    binaryBasis b i = reduce L (b i) := by
  simp [binaryBasis, ModN.basis_apply_eq_mkQ]

variable [Fintype ι]

/-- Any integral lattice basis also gives a rational basis. -/
noncomputable def rationalBasis (b : Basis κ ℤ (integralPoints L)) : Basis κ ℚ L :=
  b.ofIsLocalizedModule ℚ ℤ⁰ (toRational L)

@[simp] theorem rationalBasis_apply (b : Basis κ ℤ (integralPoints L)) (i : κ) :
    rationalBasis b i = toRational L (b i) := by
  simp [rationalBasis]

variable (L)

theorem finrank_integralPoints : finrank ℤ (integralPoints L) = finrank ℚ L := by
  let b := Free.chooseBasis ℤ (integralPoints L)
  rw [finrank_eq_card_basis b, finrank_eq_card_basis (rationalBasis b)]

/-- Saturated reduction preserves dimension, including the empty and full spaces. -/
@[simp] theorem finrank_modTwo : finrank (ZMod 2) (modTwo L) = finrank ℚ L := by
  let b := Free.chooseBasis ℤ (integralPoints L)
  rw [finrank_eq_card_basis (binaryBasis b), finrank_eq_card_basis (rationalBasis b)]

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Orthogonal complements commute with saturated reduction

Orthogonality descends directly on integral
lifts. Dimension preservation supplies the reverse containment.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Binary

variable {ι : Type} [Fintype ι]

/-- Orthogonality of integral words over the rationals survives reduction. -/
theorem dotProduct_modTwo_eq_zero {z w : ι → ℤ}
    (h : (fun i => (z i : ℚ)) ⬝ᵥ (fun i => (w i : ℚ)) = 0) :
    (fun i => (z i : ZMod 2)) ⬝ᵥ (fun i => (w i : ZMod 2)) = 0 := by
  have hz : z ⬝ᵥ w = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa [dotProduct] using h
  simpa [dotProduct] using congrArg (Int.cast (R := ZMod 2)) hz

theorem modTwo_dual_le (L : Submodule ℚ (ι → ℚ)) :
    modTwo (dual L) ≤ dual (modTwo L) := by
  rintro _ ⟨w, hw, rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨z, hz, rfl⟩
  exact dotProduct_modTwo_eq_zero (mem_dual.mp (mem_integralPoints.mp hw) _ hz)

@[simp] theorem modTwo_dual (L : Submodule ℚ (ι → ℚ)) :
    modTwo (dual L) = dual (modTwo L) := by
  apply Submodule.eq_of_le_of_finrank_eq (modTwo_dual_le L)
  simp [finrank_dual]

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Presentations with an odd maximal minor

Writing a lattice basis as rows gives independent reductions. A nonsingular
binary minor witnesses odd content, so dividing by the content cannot remove
any power of two.
-/

set_option autoImplicit false

open Module Matrix Submodule

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Cap GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r : ℕ} {L : Submodule ℚ (ι → ℚ)}

/-- Use the same integer entries for a rational presentation and a binary basis. -/
theorem exists_simultaneous_presentation (L : Submodule ℚ (ι → ℚ)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Presents A L ∧
      LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row ∧
      span (ZMod 2) (Set.range (A.map (Int.castRingHom (ZMod 2))).row) = modTwo L := by
  let b := finBasis ℤ (integralPoints L)
  let A := Matrix.of fun i j => (b i).val j
  have hq : (A.map (Int.castRingHom ℚ)).row = L.subtype ∘ rationalBasis b := by
    funext i j
    rw [Function.comp_apply, rationalBasis_apply]
    rfl
  have hb : (A.map (Int.castRingHom (ZMod 2))).row = (modTwo L).subtype ∘ binaryBasis b := by
    funext i j
    rw [Function.comp_apply, binaryBasis_apply]
    rfl
  refine ⟨_, A, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hq]
    exact (rationalBasis b).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr L.subtype_injective)
  · rw [rowSpace, hq, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]
  · rw [hb]
    exact (binaryBasis b).linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (modTwo L).subtype_injective)
  · rw [hb, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]

theorem exists_odd_minor {A : Matrix (Fin r) ι ℤ}
    (hA : LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row) :
    ∃ I, ¬ 2 ∣ magnitude A I := by
  obtain ⟨I, hI⟩ := (independent_iff_square (A.map (Int.castRingHom (ZMod 2)))ᵀ).mp hA
  rw [← transpose_submatrix, det_transpose] at hI
  have hcast : ((A.submatrix id I).det : ZMod 2) ≠ 0 := by
    rw [Int.cast_det]
    exact hI
  refine ⟨I, fun h => hcast ?_⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs]
  simpa [magnitude] using h

theorem exists_presentation_odd_content (L : Submodule ℚ (ι → ℚ)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Presents A L ∧ ¬ 2 ∣ content A := by
  obtain ⟨r, A, hA, hi, _⟩ := exists_simultaneous_presentation L
  obtain ⟨I, hI⟩ := exists_odd_minor hi
  exact ⟨r, A, hA, fun h => hI (h.trans (content_dvd A I))⟩

theorem pow_two_dvd_normalized {A : Matrix (Fin r) ι ℤ} (hA : ¬ 2 ∣ content A)
    (I : Fin r → ι) {d : ℕ} (hd : 2 ^ d ∣ magnitude A I) :
    2 ^ d ∣ normalized A I := by
  rw [← content_mul_normalized A I] at hd
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hA).pow_left d
  exact hc.dvd_of_dvd_mul_left hd

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Projection and section of saturated reductions

The two natural inclusions point in opposite directions. Their codimensions
agree by rank-nullity, and both vanish precisely at full projected rank.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Binary

variable {ι : Type} (L : Submodule ℚ (ι → ℚ)) (S : Set ι)

theorem project_modTwo_le : project (modTwo L) S ≤ modTwo (project L S) := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact mem_modTwo.mpr ⟨fun i : S => z i, mem_project.mpr ⟨_, mem_integralPoints.mp hz, rfl⟩, rfl⟩

variable [Fintype ι]

theorem modTwo_sectionSpace_le : modTwo (sectionSpace L S) ≤ sectionSpace (modTwo L) S := by
  classical
  rw [← dual_le_dual_iff, ← modTwo_dual, dual_sectionSpace, dual_sectionSpace, ← modTwo_dual]
  exact project_modTwo_le (dual L) S

theorem finrank_project_modTwo_le :
    finrank (ZMod 2) (project (modTwo L) S) ≤ finrank ℚ (project L S) := by
  classical
  simpa using Submodule.finrank_mono (project_modTwo_le L S)

theorem finrank_sectionSpace_modTwo_ge :
    finrank ℚ (sectionSpace L S) ≤ finrank (ZMod 2) (sectionSpace (modTwo L) S) := by
  classical
  simpa using Submodule.finrank_mono (modTwo_sectionSpace_le L S)

/-- The gain in the section on one shore equals the rank loss on the other. -/
theorem sectionSpace_gain_eq_project_loss :
    finrank (ZMod 2) (sectionSpace (modTwo L) S) - finrank ℚ (sectionSpace L S) =
      finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ) := by
  have h := finrank_sectionSpace_add_finrank_project (modTwo L) S
  rw [finrank_modTwo] at h
  have := finrank_sectionSpace_add_finrank_project L S
  omega

theorem project_modTwo_eq_iff :
    project (modTwo L) S = modTwo (project L S) ↔
      finrank (ZMod 2) (project (modTwo L) S) = finrank ℚ (project L S) := by
  classical
  rw [← finrank_modTwo (project L S)]
  exact ⟨congrArg (fun U : Submodule (ZMod 2) (S → ZMod 2) => finrank (ZMod 2) U),
    Submodule.eq_of_le_of_finrank_eq (project_modTwo_le L S)⟩

theorem modTwo_sectionSpace_eq_iff :
    modTwo (sectionSpace L S) = sectionSpace (modTwo L) S ↔
      project (modTwo L) Sᶜ = modTwo (project L Sᶜ) := by
  classical
  rw [project_modTwo_eq_iff]
  have h := sectionSpace_gain_eq_project_loss L S
  have := finrank_sectionSpace_modTwo_ge L S
  have := finrank_project_modTwo_le L Sᶜ
  constructor
  · intro he
    rw [← he, finrank_modTwo] at h
    omega
  · intro he
    apply Submodule.eq_of_le_of_finrank_eq (modTwo_sectionSpace_le L S)
    rw [finrank_modTwo]
    omega

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Extending a projection without decreasing its binary rank loss

Enlarge the label set by one coordinate visible on the rational kernel.
Rational rank increases and binary rank grows by at most one. Iteration
produces a full-rank projection with at least the original rank loss.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Binary

variable {ι K : Type} [Fintype ι] [Field K] (U : Submodule K (ι → K)) (S : Set ι)

/-- The extra rank comes from reading the new coordinate on the old kernel. -/
theorem finrank_project_insert (i : ι) :
    finrank K (project U (insert i S)) = finrank K (project U S) +
      finrank K ((U ⊓ LinearMap.ker (restrictCoords K S)).map
        (LinearMap.proj i : (ι → K) →ₗ[K] K)) := by
  let p : (ι → K) →ₗ[K] K := LinearMap.proj i
  have hk : (U ⊓ LinearMap.ker (restrictCoords K S)) ⊓ LinearMap.ker p =
      U ⊓ LinearMap.ker (restrictCoords K (insert i S)) := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hx, hs⟩, hi⟩
      refine ⟨hx, funext ?_⟩
      rintro ⟨j, hj⟩
      rcases Set.mem_insert_iff.mp hj with rfl | hj
      · exact hi
      · exact congrFun hs ⟨j, hj⟩
    · rintro ⟨hx, hs⟩
      exact ⟨⟨hx, funext fun j => congrFun hs ⟨j, Set.mem_insert_of_mem _ j.property⟩⟩,
        congrFun hs ⟨i, Set.mem_insert i S⟩⟩
  have h := finrank_map_add_finrank_inf_ker (U ⊓ LinearMap.ker (restrictCoords K S)) p
  rw [hk] at h
  unfold p at h
  have := finrank_map_add_finrank_inf_ker U (restrictCoords K S)
  have := finrank_map_add_finrank_inf_ker U (restrictCoords K (insert i S))
  unfold project
  omega

theorem finrank_project_insert_le (i : ι) :
    finrank K (project U (insert i S)) ≤ finrank K (project U S) + 1 := by
  rw [finrank_project_insert, ← finrank_self K]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

theorem exists_finrank_project_insert_gt (h : finrank K (project U S) < finrank K U) :
    ∃ i, finrank K (project U S) < finrank K (project U (insert i S)) := by
  have hk : U ⊓ LinearMap.ker (restrictCoords K S) ≠ ⊥ := by
    intro he
    have hr := finrank_map_add_finrank_inf_ker U (restrictCoords K S)
    rw [he, finrank_bot, add_zero] at hr
    exact h.ne hr
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine ⟨i, ?_⟩
  rw [finrank_project_insert]
  apply Nat.lt_add_of_pos_right
  apply Nat.pos_of_ne_zero
  rw [Ne, Submodule.finrank_eq_zero]
  intro he
  apply hi
  have hm := Submodule.mem_map_of_mem
    (f := (LinearMap.proj i : (ι → K) →ₗ[K] K)) hx
  rw [he] at hm
  exact hm

/-- For rank loss it suffices to consider projections of full rational rank. -/
theorem exists_full_rank_projection (L : Submodule ℚ (ι → ℚ)) (S : Set ι) :
    ∃ T : Set ι, S ⊆ T ∧ finrank ℚ (project L T) = finrank ℚ L ∧
      finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S) ≤
        finrank ℚ L - finrank (ZMod 2) (project (modTwo L) T) := by
  by_cases he : finrank ℚ (project L S) = finrank ℚ L
  · exact ⟨S, Set.Subset.rfl, he, by rw [he]⟩
  have hlt := lt_of_le_of_ne (finrank_project_le L S) he
  obtain ⟨i, hi⟩ := exists_finrank_project_insert_gt L S hlt
  obtain ⟨T, hT, hr, hl⟩ := exists_full_rank_projection L (insert i S)
  have := finrank_project_insert_le (modTwo L) S i
  exact ⟨T, Set.Subset.trans (Set.subset_insert i S) hT, hr, by omega⟩
termination_by finrank ℚ L - finrank ℚ (project L S)
decreasing_by omega

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Binary rank loss divides every integral determinant

Whenever the reduced rows are dependent, a nontrivial binary relation gives
an even sum of rows. Replace one of the participating rows by half this sum.
The determinant halves and the containing binary space grows by at most one
dimension. This avoids any choice of pivot order or nonvanishing minors.
-/

set_option autoImplicit false

open Module Matrix

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem halve_det (A : Matrix ι ι ℤ) (U : Submodule (ZMod 2) (ι → ZMod 2))
    (h : ∀ i, (fun j => (A i j : ZMod 2)) ∈ U) (hU : finrank (ZMod 2) U < Fintype.card ι) :
    ∃ (B : Matrix ι ι ℤ) (V : Submodule (ZMod 2) (ι → ZMod 2)),
      A.det = 2 * B.det ∧ (∀ i, (fun j => (B i j : ZMod 2)) ∈ V) ∧
      finrank (ZMod 2) V ≤ finrank (ZMod 2) U + 1 := by
  let r : ι → U := fun i => ⟨_, h i⟩
  have hdep : ¬ LinearIndependent (ZMod 2) r :=
    fun hi => hU.not_ge hi.fintype_card_le_finrank
  obtain ⟨f, hf, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let c : ι → ℤ := fun i => (f i).val
  have hck : c k = 1 := by
    have hfk : f k = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hk
    unfold c
    rw [hfk]
    decide
  have heven (j : ι) : (2 : ℤ) ∣ (∑ i, c i • A i) j := by
    have hj := congrArg (fun x : U => x.val j) hf
    have hz : (((∑ i, c i • A i) j : ℤ) : ZMod 2) = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, c,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      simpa [r, Finset.sum_apply] using hj
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  choose w hw using heven
  have hw' : ∑ i, c i • A i = (2 : ℤ) • w := funext hw
  let v : ι → ZMod 2 := fun j => (w j : ZMod 2)
  refine ⟨A.updateRow k w, U ⊔ Submodule.span (ZMod 2) {v}, ?_, ?_, ?_⟩
  · have heq := A.det_updateRow_sum k c
    rw [hw', det_updateRow_smul, hck, one_smul] at heq
    exact heq.symm
  · intro i
    by_cases hi : i = k
    · subst i
      simp only [updateRow_self]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))
    · simp only [updateRow_ne hi]
      exact Submodule.mem_sup_left (h i)
  · have hd : finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) ≤ 1 := by
      by_cases hv : v = 0
      · rw [hv, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
        exact Nat.zero_le _
      · exact le_of_eq (finrank_span_singleton hv)
    have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {v})
    omega

/-- A codimension of at least `d` forces a factor of `2^d`. -/
theorem pow_two_dvd_det (A : Matrix ι ι ℤ) (U : Submodule (ZMod 2) (ι → ZMod 2))
    (h : ∀ i, (fun j => (A i j : ZMod 2)) ∈ U) {d : ℕ}
    (hd : d + finrank (ZMod 2) U ≤ Fintype.card ι) : (2 : ℤ) ^ d ∣ A.det := by
  induction d generalizing A U with
  | zero => simp
  | succ d ih =>
    obtain ⟨B, V, heq, hB, hV⟩ := halve_det A U h (by omega)
    rw [heq, pow_succ']
    exact mul_dvd_mul_left _ (ih B V hB (by omega))

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Binary rank loss is bounded by the logarithm of the cap

Some nonzero normalized minor is divisible by two to the power of the entire
loss. This includes rank zero and does not require constructing a chart.
-/

set_option autoImplicit false

open Module Matrix Submodule

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Binary Cap

variable {ι : Type} [Fintype ι] {r : ℕ} {L : Submodule ℚ (ι → ℚ)}
  {A : Matrix (Fin r) ι ℤ}

omit [Fintype ι] in
/-- Restricting all rows still presents the projection if it has full rank. -/
theorem presents_project_of_full_rank (hA : Presents A L) (S : Set ι)
    (hS : finrank ℚ (project L S) = finrank ℚ L) :
    Presents (A.submatrix id (fun i : S => i.val)) (project L S) := by
  classical
  have he : rowSpace (A.submatrix id (fun i : S => i.val)) = project L S := by
    rw [project, ← hA.2, rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨?_, he⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  exact (he ▸ hS.trans hA.dim).symm

/-- A projected square minor has at least the divisibility forced by its
binary rank deficit, independently of whether the rational projection is full. -/
theorem pow_two_dvd_project_magnitude (hA : Presents A L) (S : Set ι)
    (I : Fin r → S) {d : ℕ} (hd : d + finrank (ZMod 2) (project (modTwo L) S) ≤ r) :
    2 ^ d ∣ magnitude A (fun i => (I i).val) := by
  classical
  let F := LinearMap.funLeft (ZMod 2) (ZMod 2) I
  let U := (project (modTwo L) S).map F
  let B := A.submatrix id (fun i => (I i).val)
  have h (i : Fin r) : (fun j => (B i j : ZMod 2)) ∈ U := by
    have hi : (fun j => (A i j : ℚ)) ∈ L := by
      rw [← hA.2]
      exact subset_span ⟨i, rfl⟩
    have hm : (fun j => (A i j : ZMod 2)) ∈ modTwo L := mem_modTwo.mpr ⟨A i, hi, rfl⟩
    exact mem_map_of_mem (f := F) (mem_project.mpr ⟨_, hm, rfl⟩)
  have hu : d + finrank (ZMod 2) U ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    exact (Nat.add_le_add_left (Submodule.finrank_map_le F _) _).trans hd
  simpa [magnitude, B] using Int.natAbs_dvd_natAbs.mpr (pow_two_dvd_det B U h hu)

/-- At least one nonzero primitive coordinate carries the entire loss. -/
theorem exists_spectrum_multiple_of_rank_loss_pow (L : Submodule ℚ (ι → ℚ)) (S : Set ι) :
    ∃ n ∈ spectrum L,
      2 ^ (finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S)) ∣ n := by
  classical
  obtain ⟨T, _, ht, hl⟩ := exists_full_rank_projection L S
  obtain ⟨r, A, hA, hc⟩ := exists_presentation_odd_content L
  obtain ⟨I, hI⟩ := (presents_project_of_full_rank hA T ht).exists_ne_zero
  let J : Fin r → ι := fun i => (I i).val
  refine ⟨normalized A J, ⟨r, A, hA, (normalized_ne_zero_iff A J).mpr hI, J, rfl⟩, ?_⟩
  apply pow_two_dvd_normalized hc
  apply pow_two_dvd_project_magnitude hA T I
  have := finrank_project_modTwo_le L T
  have := hA.dim
  omega

theorem rank_loss_le_log_rho (L : Submodule ℚ (ι → ℚ)) (S : Set ι) :
    finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S) ≤ Nat.log 2 (rho L) := by
  obtain ⟨n, hn, hd⟩ := exists_spectrum_multiple_of_rank_loss_pow L S
  exact Nat.le_log_of_pow_le (by decide)
    ((Nat.le_of_dvd (pos_of_mem_spectrum hn) hd).trans (le_csSup (spectrum_finite L).bddAbove hn))

theorem rank_loss_le_log_of_atMost {D : ℕ} (h : AtMost L D) (S : Set ι) :
    finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S) ≤ Nat.log 2 D :=
  (rank_loss_le_log_rho L S).trans (Nat.log_mono_right (rho_le_iff.mpr h))

theorem project_modTwo_of_atMost_one (h : AtMost L 1) (S : Set ι) :
    project (modTwo L) S = modTwo (project L S) := by
  rw [project_modTwo_eq_iff]
  have hl := rank_loss_le_log_of_atMost h S
  rw [Nat.log_one_right] at hl
  exact le_antisymm (finrank_project_modTwo_le L S)
    (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hl))

theorem modTwo_sectionSpace_of_atMost_one (h : AtMost L 1) (S : Set ι) :
    modTwo (sectionSpace L S) = sectionSpace (modTwo L) S :=
  (modTwo_sectionSpace_eq_iff L S).mpr (project_modTwo_of_atMost_one h Sᶜ)

end GroupOptimization.DeltaModularIP.Shared.Saturation

/-!
# Completing chart minors

If some columns form the identity then any minor on distinct rows equals
a full minor, by adjoining the identity columns indexed by omitted rows.
This works over a commutative ring and in rank zero.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Saturation

open Matrix

variable {R ι : Type} [CommRing R] {r k : ℕ} {T : Matrix (Fin r) ι R} {I : Fin r → ι}

theorem exists_full_minor_eq_of_identity (ht : T.submatrix id I = 1)
    (f : Fin k → Fin r) (g : Fin k → ι) (hf : Function.Injective f) :
    ∃ J : Fin r → ι, (T.submatrix id J).det = (T.submatrix f g).det := by
  classical
  let C := {i : Fin r // i ∉ Set.range f}
  let e : Fin k ⊕ C ≃ Fin r :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl C)).trans
      (Equiv.sumCompl (fun i => i ∈ Set.range f))
  let J := Sum.elim g (fun i : C => I i.val) ∘ e.symm
  have hl (i : Fin k) : e (.inl i) = f i := rfl
  have hr (i : C) : e (.inr i) = i.val := rfl
  have hjl (i : Fin k) : J (f i) = g i := by rw [← hl]; simp [J]
  have hjr (i : C) : J i.val = I i.val := by
    change J (e (.inr i)) = I i.val
    simp [J]
  have hide (i j : Fin r) : T i (I j) = if i = j then 1 else 0 := by
    change T.submatrix id I i j = _
    rw [ht, Matrix.one_apply]
  have heq : (T.submatrix id J).submatrix e e =
      fromBlocks (T.submatrix f g) 0 (T.submatrix (fun i : C => i.val) g) 1 := by
    ext (i | i) (j | j) <;> simp only [submatrix_apply, id_eq, hjl, hjr, hl, hr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    · rw [hide, ite_eq_right (show f i ≠ j.val from fun h => j.property ⟨i, h⟩)]
      rfl
    · simp only [hide, Matrix.one_apply, Subtype.val_inj]
  refine ⟨J, ?_⟩
  rw [← det_submatrix_equiv_self e, heq, det_fromBlocks_zero₁₂, det_one, mul_one]

theorem isTotallyUnimodular_of_identity (ht : T.submatrix id I = 1)
    (h : ∀ J : Fin r → ι, (T.submatrix id J).det ∈ Set.range SignType.cast) :
    T.IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k f g
  by_cases hf : Function.Injective f
  · obtain ⟨J, hJ⟩ := exists_full_minor_eq_of_identity ht f g hf
    exact hJ ▸ h J
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext; simp [hij])]
    exact ⟨0, rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Saturation
