import GeneralDeltaChallenges.Paper3Sparse

/-! # D.2. Switching at all the marked grid sites -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Grid Interior Paper.S3.Sparse Switch Function
open scoped Classical


/-- The common coloring in Movable specifies the partition off the sites.
The ground is none. Every Boolean choice adds each site to its assigned
branch or to ground. The Lean parameter is the number of unit steps. -/
def SwitchingSites : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ c : ℕ, 1 ≤ c ∧
    ∀ {n : ℕ} (S : Set (Vertex n)), S.ncard ≤ h → separated c S →
      (∀ x ∈ S, deep c x) → ∀ {J : Type} [Fintype J] (g : S → J), Surjective g →
        Movable left right (Subtype.val : S → Vertex n) g

end GroupOptimization.GeneralDeltaIP.Astra.Disk
