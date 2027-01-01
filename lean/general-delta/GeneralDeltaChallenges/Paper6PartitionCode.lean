import GeneralDeltaChallenges.Paper6Arity
import GeneralDeltaChallenges.RegularCutCode
import GeneralDeltaChallenges.BitPrograms

/-! # Theorem 6.3. Computing both rounds of the anchored partition

The input consists of binary row generators (which may be redundant)
and a mask identifying the edges of the distinguished clique. Each
output vector records one class number per original column.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode

def classes {n : ℕ} (p : Fin n → Fin n) := Value.vec n fun j ↦ .idx (p j).val

def PartitionCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {K : ∀ i, Finset (Fin (n i))},
    BitData src (fun i ↦ SignTable.source (A i)) → BitData src (fun i ↦ .mask (K i)) →
    ∃ (q p : ∀ i, Fin (n i) → Fin (n i)),
      BitData src (fun i ↦ .pair (classes (q i)) (classes (p i))) ∧
      ∀ i, Upper (space (A i)) (↑(K i)) (q i) (p i)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
