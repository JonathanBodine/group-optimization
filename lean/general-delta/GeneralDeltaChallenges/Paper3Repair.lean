import GeneralDeltaChallenges.RepairDisplay
import GeneralDeltaChallenges.RepairMatrix

/-! # Simultaneous pair repair of the graph of a linear map (Lemma 3.13) -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations PairRepair Module

/-- The two alternatives use sections with three disjoint mark bases,
or rank edits for the output tables of all physical coordinate bases.
The repaired linear map has even values on its entire domain. -/
def SimultaneousRepair : Prop :=
  ∀ k : ℕ, ∃ h : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M), (∀ x ∈ U, ∑ i, f x i = 0) →
    ((∀ L, Section (display U f) L → ∀ B : Fin 3 → Set (E ⊕ M),
        Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
        (∀ i, B i ⊆ output E M ∧ chart L (B i)) → finrank (ZMod 2) L ≤ 3*k) ∨
      (∀ B A, OutputTable (display U f) B A → matrixCost A k)) →
    ∃ (V : Space E) (g : Bits E →ₗ[ZMod 2] Bits M),
      (∀ x, ∑ i, g x i = 0) ∧
      distance U V ≤ h ∧ distance (U ⊓ LinearMap.ker f) (V ⊓ LinearMap.ker g) ≤ h ∧
      finrank (ZMod 2) (LinearMap.range (f-g)) ≤ h ∧
      distance (display U f) (display V g) ≤ h ∧
      ∀ x, Pair.Elementary V x → wt (g x) ≤ 2

end GroupOptimization.GeneralDeltaIP.Paper.S3
