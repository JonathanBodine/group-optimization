import GeneralDeltaChallenges.MarkCount

/-! # B.13. A bound for selected bad blocks with arbitrary suppliers -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks

open Binary Block Wing Finset Function
open scoped Classical

def Selected : Prop :=
  ∀ k a : ℕ, ∃ b : ℕ, ∀ {ι C : Type} [Fintype ι] [Fintype C]
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I : Set ι) (M : Finset C),
    Flag.nonregularity B ≤ k → Pivots B p I → (∀ c, cutOrder B (fiber p c) ≤ 2) →
    Flag.InternalTest (center B I) a →
    (∀ c, cutOrder B (fiber p c) = 2 → Shows (center B I) (fiber p c) Set.univ) →
    (∀ c ∈ M, BadWing B (fiber p c)) → Linked (order B p) M → M.card ≤ b

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks
