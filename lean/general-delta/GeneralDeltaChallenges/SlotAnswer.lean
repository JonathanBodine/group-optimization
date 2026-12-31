import GeneralDeltaChallenges.SlotList

/-! # A table of candidate placements associated with one proposed guide -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def planned (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m) :=
  ∃ b x, accepts g T b x ∧ ∀ i, (design g T G i (b i)).good g (T i (b i)) (x i)

def handles (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m) (Y : Table s r m) :=
  ∀ i a, assesses g (T i a) (design g T G i a) (Y i a)

def Answer : Prop :=
  ∀ {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m} {G : Guide s k m}
    {Y : Table s r m}, handles g T G Y →
    (¬ planned g T G ∧ result Y = noResult) ∨
    ∃ z, reply g T (withResult z) ∧ result Y = withResult z

end GroupOptimization.GeneralDeltaIP.PathSlots
