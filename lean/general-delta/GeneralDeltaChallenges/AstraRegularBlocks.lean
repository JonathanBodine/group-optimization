import GeneralDeltaChallenges.MarkNetwork
import GeneralDeltaChallenges.MarkStop
import GeneralDeltaChallenges.PairRefine
import GeneralDeltaChallenges.BlockDetach
import GeneralDeltaChallenges.BlockOne

/-! # Blocks, marked triples and amalgams -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks

open Binary Block Wing Finset Function
open scoped Classical

/-- B.10. The supplier assertion applies to every system, in particular the
one constructed by the second order partition theorem. -/
def PartitionLaws : Prop := Block.OrderOne ∧ Wing.OrderTwo ∧ Wing.Suppliers

/-- B.11. No regularity assumption on the individual sections or projections. -/
def FreeDetach : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (T : Finset C), (∀ c ∈ T, Bad B (fiber p c)) →
    ∃ H L : Finset C, ∃ V, Disjoint H L ∧ H ∪ L = T ∧ Replaced B p H L V ∧
      distance B V ≤ 2 * 2 ^ (Flag.nonregularity B + 1)

open Mark

/-- Whole selected triples on either side, before majority rounding. -/
def linkedWhole {ι C : Type} [Fintype ι] [Fintype C]
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι) :=
  ∀ S, Mark.Clean e univ S →
    2 * min (side e univ S).card (side e univ Sᶜ).card ≤ cutOrder B S

/-- B.12. IsStar includes three distinct neighbors. -/
def Six : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ l : ℕ, ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι),
    l ≤ Fintype.card C → Separated e univ → (∀ c, Triangle (model G cog) (e c)) →
    (cog = true → ∀ c, ∃ u a, IsStar G (e c) u a) →
    linkedWhole (model G cog) e → Exhibits (model G cog) e univ n

/-- B.J. Independence of the two planes via arbitrary simultaneous readings. -/
def SmallestLaws : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι), Smallest B e →
    InternalFour B ∧ Simple B ∧ (∀ c, Triangle B (e c)) ∧
      ∀ c d, c ≠ d → ∀ a b u v, ∃ x ∈ B,
        x (e c 0) = a ∧ x (e c 1) = b ∧ x (e d 0) = u ∧ x (e d 1) = v

/-- B.16. The common even-valued map describes the dual graphic frame. -/
def Amalgam : Prop :=
  ∀ {E : Type} [Fintype E] (J : Relations.Space E) (S : Set E), Pair.Join J S →
    ∃ (C V : Type) (_ : Fintype C) (_ : Fintype V) (tag : E → C)
      (A : Relations.Space E) (f : Relations.Bits E →ₗ[ZMod 2] Relations.Bits V),
      Clique.Refines tag (Pair.shore S) ∧ J = A ⊓ LinearMap.ker f ∧ Pair.Cells A tag f ∧
        ∀ c, cutOrder J (tag ⁻¹' {c}) ≤ 2

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks
