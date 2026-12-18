module

public import GroupOptimization.Statements.Polyhedra
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Localization.Integer

/-!
# Circuits in real subspaces

Definitions for Paper II, §2.  Support minimality is tested against all real
vectors in the subspace.  In particular, the definition does not presume an
integer kernel description of the subspace or rational coordinates for the
vector being decomposed.
-/

@[expose] public section

namespace GroupOptimization.Circuits

open Function Finset Module

variable {ι : Type} {U : Submodule ℝ (ι → ℝ)} {x y : ι → ℝ}

/-- Real realization of integer coordinates. -/
def realVec (v : ι → ℤ) : ι → ℝ := fun i ↦ v i

@[simp] theorem realVec_apply (v : ι → ℤ) (i : ι) : realVec v i = v i := rfl

@[simp] theorem realVec_zero : realVec (0 : ι → ℤ) = 0 := by ext; simp

theorem realVec_injective : Injective (realVec (ι := ι)) := by
  intro a b h
  ext i
  simpa using congrFun h i

@[simp] theorem realVec_eq_zero {v : ι → ℤ} : realVec v = 0 ↔ v = 0 := by
  rw [← realVec_zero, realVec_injective.eq_iff]

@[simp] theorem support_realVec (v : ι → ℤ) : support (realVec v) = support v := by
  ext i
  simp [mem_support]

/-- Inclusion-minimal nonempty support inside U, with no normalization. -/
structure Elementary (U : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) : Prop where
  ne : x ≠ 0
  mem : x ∈ U
  minimal : ∀ y ∈ U, y ≠ 0 → support y ⊆ support x → support y = support x

/-- A circuit has either orientation, and primitive integer coordinates. -/
structure Circuit [Fintype ι] (U : Submodule ℝ (ι → ℝ)) (g : ι → ℤ) : Prop where
  elementary : Elementary U (realVec g)
  primitive : univ.gcd (fun i ↦ (g i).natAbs) = 1

/-- Conformality in the sense of Paper II. There is no bound on magnitude here. -/
def Conforms (x y : ι → ℝ) : Prop :=
  ∀ i, (y i = 0 → x i = 0) ∧ 0 ≤ x i * y i

theorem exists_coord {M : Type} [Zero M] {w : ι → M} (hw : w ≠ 0) :
    ∃ i, w i ≠ 0 := by
  by_contra! h
  exact hw (funext h)

/-- Any vector supported on an elementary support is on the same line. -/
theorem Elementary.line (hx : Elementary U x) (hy : y ∈ U) (hs : support y ⊆ support x) :
    ∃ a : ℝ, y = a • x := by
  obtain ⟨i, hi⟩ := exists_coord hx.ne
  refine ⟨y i / x i, sub_eq_zero.mp ?_⟩
  by_contra h
  have he := hx.minimal _ (U.sub_mem hy (U.smul_mem (y i / x i) hx.mem)) h (by
    intro j hj
    change y j - y i / x i * x j ≠ 0 at hj
    by_contra hj'
    have hxj : x j = 0 := not_ne_iff.mp hj'
    have hyj : y j = 0 := not_ne_iff.mp (mt (@hs j) hj')
    simp [hxj, hyj] at hj)
  have hz : i ∈ support (y - (y i / x i) • x) := he.symm ▸ (show i ∈ support x from hi)
  exact hz (show y i - y i / x i * x i = 0 by rw [div_mul_cancel₀ _ hi, sub_self])

theorem Elementary.of_support (hx : Elementary U x) (hy : y ∈ U) (hne : y ≠ 0)
    (hs : support y ⊆ support x) : Elementary U y := by
  have he := hx.minimal _ hy hne hs
  exact ⟨hne, hy, fun v hv hv' hvs ↦ (hx.minimal v hv hv' (hvs.trans hs)).trans he.symm⟩

theorem Circuit.neg [Fintype ι] {g : ι → ℤ} (h : Circuit U g) : Circuit U (-g) := by
  have hneg : realVec (-g) = -realVec g := by ext; simp
  refine ⟨?_, by simpa using h.primitive⟩
  rw [hneg]
  exact h.elementary.of_support (U.neg_mem h.elementary.mem)
    (neg_ne_zero.mpr h.elementary.ne) (by simp)

/-- Factor an integer vector into its content and a primitive vector. -/
theorem primitiveFactor [Fintype ι] {w : ι → ℤ} (hw : w ≠ 0) :
    ∃ (d : ℕ) (g : ι → ℤ), 0 < d ∧ (∀ i, w i = d * g i) ∧
      univ.gcd (fun i ↦ (g i).natAbs) = 1 := by
  let f := fun i ↦ (w i).natAbs
  let d := univ.gcd f
  obtain ⟨i, hi⟩ := exists_coord hw
  have hi' : f i ≠ 0 := Int.natAbs_ne_zero.mpr hi
  have hd : d ≠ 0 := fun h ↦ hi' ((gcd_eq_zero_iff.mp h) i (mem_univ i))
  have dvd : ∀ j, (d : ℤ) ∣ w j := by
    intro j
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact gcd_dvd (mem_univ j)
  choose g hg using dvd
  refine ⟨d, g, Nat.pos_of_ne_zero hd, hg, extract_gcd' f _ ⟨i, mem_univ i, hi'⟩ ?_⟩
  intro j _
  simpa [f, d, Int.natAbs_mul] using congrArg Int.natAbs (hg j)

end GroupOptimization.Circuits
