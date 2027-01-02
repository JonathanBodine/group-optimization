import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)

namespace fewZeroPins_aux_Proof

open Shared Shared.Gain Shared.Flow SignedCycles
open minorBoundOfSystem_aux_Proof Finset

variable {S : TUBlocks n} {v r c : ℕ}

def fewZeroPins_aux_sites (Λ : TerminalList v) :=
  univ.filter fun u ↦ (Λ.sign u).isSome

theorem fewZeroPins_aux_site (Λ : TerminalList v) {u : Fin v} {a : ℤˣ}
    (hu : Λ.sign u = some a) : u ∈ fewZeroPins_aux_sites Λ := by
  simp [fewZeroPins_aux_sites, hu]

theorem fewZeroPins_aux_sign_eq {J : Type} [Fintype J] (A : Matrix (Fin r) J ℤ)
    (ε : J → ℤˣ) :
    signedSpace (kernel A) ε = kernel (Matrix.of fun i j ↦ A i j * (ε j : ℤ)) := by
  let D := diagonal fun i ↦ (ε i : ℤ)
  have mat : (Matrix.of fun i j ↦ A i j * (ε j : ℤ)) = A * D := by ext; simp [D, mul_diagonal]
  rw [mat]
  have dd : D * D = 1 := by
    unfold D
    rw [diagonal_mul_diagonal]
    have eq : (fun i ↦ (ε i : ℤ) * (ε i : ℤ)) = (fun _ ↦ (1 : ℤ)) :=
      funext fun i ↦ congrArg Units.val (Int.units_mul_self _)
    rw [eq, diagonal_one]
  have invol (x : J → ℚ) : overQ D *ᵥ overQ D *ᵥ x = x := by
    rw [mulVec_mulVec, overQ, ← Matrix.map_mul, dd, Matrix.map_one, one_mulVec] <;> simp
  ext x
  change (∃ y, overQ A *ᵥ y = 0 ∧ overQ D *ᵥ y = x) ↔ overQ (A * D) *ᵥ x = 0
  have eq : overQ (A * D) = overQ A * overQ D := Matrix.map_mul
  rw [eq, ← mulVec_mulVec]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [invol, hy]
  exact fun h ↦ ⟨_, h, invol x⟩

theorem fewZeroPins_aux_signed {J : Type} [Fintype J] {L : RationalSpace J}
    (h : TUKernel L) (ε : J → ℤˣ) : TUKernel (signedSpace L ε) := by
  obtain ⟨r, A, tu, rfl⟩ := h
  rw [fewZeroPins_aux_sign_eq]
  refine ⟨r, _, ?_, rfl⟩
  have t := Polyhedra.tu_signs tu (fun _ ↦ 1) ε
  have h : (Matrix.of fun i j ↦ (↑((fun _ : Fin r ↦ (1 : ℤˣ)) i) : ℤ) * A i j * (ε j : ℤ)) =
      (Matrix.of fun i j ↦ A i j * (ε j : ℤ)) := by ext; simp
  rw [← h]
  exact t

end fewZeroPins_aux_Proof
end GroupOptimization.DeltaModularIP.StableBox
end
