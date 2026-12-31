import GeneralDeltaChallenges.Saturation
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module

/-!
# Rational and binary bases of a saturated lattice

A basis of the integral points gives bases over both fields, by localization
and by quotienting by twice the lattice. The latter works because an integral
point with even coordinates has its half in the same lattice.
-/

set_option autoImplicit false

open Module nonZeroDivisors

namespace GroupOptimization.GeneralDeltaIP.Saturation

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

end GroupOptimization.GeneralDeltaIP.Saturation
