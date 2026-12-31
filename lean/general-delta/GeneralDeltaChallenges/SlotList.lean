import GeneralDeltaChallenges.SlotAvailable
import GeneralDeltaChallenges.SlotRoster

/-! # Enumerating all bounded tables of advice -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

def batch {s r n m k : ℕ} (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m) :=
  Value.pair (designs g T G false) (designs g T G true)

def ListAdvice : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)},
    SP E (fun i ↦ input (g i) (T i)) →
    ∃ (d : Ω → ℕ) (G : ∀ i, Fin (d i) → Guide (s i) k (m i)),
      (∀ i, Surjective (G i)) ∧
      SP E (fun i ↦ .vec (d i) fun j ↦ batch (g i) (T i) (G i j))

end GroupOptimization.GeneralDeltaIP.PathSlots
