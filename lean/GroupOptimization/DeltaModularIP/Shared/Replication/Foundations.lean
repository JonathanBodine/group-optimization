import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Splitting

/-! # Replicating coordinates in the reduction to binary equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Replication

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

end GroupOptimization.DeltaModularIP.Shared.Replication
