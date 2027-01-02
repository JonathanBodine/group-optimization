import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.Definitions
import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayUnit

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section CapOne

open Shared

variable {E : Type} [Fintype E] {r : ℕ} {L : RationalSpace E}

theorem spacesWithMuOne_aux_exact (L : RationalSpace E) (V : BinarySpace E) :
    Exact L V ↔ μ L = 1 ∧ bin L = V := by
  rw [Exact, defect, dsym_eq]
  constructor
  · intro h
    have he : Binary.codimSum (bin L) V = 0 := by omega
    have hd := Binary.distance_le_codimSum (bin L) V
    have hp : 0 < μ L := Cap.rho_pos L
    refine ⟨?_, (Binary.distance_eq_zero_iff _ _).mp (by omega)⟩
    by_contra hn
    have := Nat.le_log_of_pow_le (b := 2) (x := 1) (y := μ L) (by decide) (by omega)
    omega
  · rintro ⟨h, rfl⟩
    simp [h]

section ExactCode

open GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates
  TrimodularIP.Program DisplayTree RecoverRegular

open private ternary ternaryCode equalCode unitPivot unitPivotCode pivot_iff from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayUnit
open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin
open private inclusionCode from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

theorem spacesWithMuOne_aux_bits {Ω : Type} {F : Env Ω} {r n : Ω → ℕ}
    {M : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (data : SP F (fun i ↦ .integerMatrix (M i)))
    (h : ∀ i j k, M i j k ∈ Set.range SignType.cast) :
    SP F (fun i ↦ BinaryCode.matrix ((M i).map (Int.castRingHom (ZMod 2)))) := by
  refine data.len.vec fun _ l j ↦ ?_
  have a := (data.pull l).get (i := fun i ↦ i.2) j
  refine a.len.vec fun G p k ↦ ?_
  refine (((a.pull p).entry k).eqQ (Run.zeroQ G)).neg.iff fun i ↦ ?_
  change (¬ (M i.1.1 i.1.2 i.2 : ℚ) = 0) ↔ (M i.1.1 i.1.2 i.2 : ZMod 2) ≠ 0
  obtain ⟨s, hs⟩ := h i.1.1 i.1.2 i.2
  rw [← hs]
  cases s <;> decide

end ExactCode
end CapOne
end GroupOptimization.DeltaModularIP
end
