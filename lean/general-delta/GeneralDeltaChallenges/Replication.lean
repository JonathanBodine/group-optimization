import GeneralDeltaChallenges.Regularity

/-! # Replicating coordinates in the reduction to binary equations -/

namespace GroupOptimization.GeneralDeltaIP.Replication

variable {ι κ : Type}

/-- Reading the same coordinate on each copy. Coordinates need not yet be
replicated surjectively, so this also covers relabelling and deletion. -/
def read (K : Type) [Field K] (π : κ → ι) : (ι → K) →ₗ[K] (κ → K) where
  toFun x j := x (π j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def copies {K : Type} [Field K] (U : Submodule K (ι → K)) (π : κ → ι) :
    Submodule K (κ → K) :=
  U.map (read K π)

/-- Structural assertions in 8eb034986983d9e2(3) and 9e0a563e0a7abc2f(2).
Zero-width rows retain a pinned copy. Hence the index map is surjective. -/
def Preserves : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (π : κ → ι), Function.Surjective π →
    ∀ L : Submodule ℚ (ι → ℚ),
      Cap.spectrum (copies L π) = Cap.spectrum L ∧
      Saturation.modTwo (copies L π) = copies (Saturation.modTwo L) π ∧
      d₂ (copies L π) = d₂ L

end GroupOptimization.GeneralDeltaIP.Replication
