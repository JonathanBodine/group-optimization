import GeneralDeltaChallenges.Paper3Sparse

/-! # 8.4 and D.1. Sharp clique exclusion and common scalar extraction -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Function Paper.S3.Sparse

def CliqueStability : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (X Y : Code K E) (p b : ℕ),
    distance X Y ≤ b → sMinor X (full K (p+4*b)) → sMinor Y (full K p)

def SparseReadings : Prop := SeparatedReadings ∧ CliqueStability

def Extraction : Prop :=
  ∀ ω s : ℕ, 2 ≤ ω → 1 ≤ s → ∃ r : ℕ, ∀ {K I V : Type} [Field K] [Fintype I]
    (A : I → V → K) (C : Finset K), C.card ≤ ω → (∀ i v, A i v ∈ C) →
    r ≤ (Set.range A).ncard →
    ∃ (a : Fin s → I) (x : Fin s × Bool → V) (η : K), Injective a ∧ Injective x ∧ η ≠ 0 ∧
      ∀ i j, A (a i) (x (j,false)) - A (a i) (x (j,true)) = if i = j then η else 0

end GroupOptimization.GeneralDeltaIP.Astra.Disk
