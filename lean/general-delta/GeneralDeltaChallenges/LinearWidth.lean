import GeneralDeltaChallenges.Minors
import GeneralDeltaChallenges.Replication

/-! # Linear width of a coordinate space

The width of an ordering is the largest cut order of one of its prefixes.
The same definition works over every field, including the binary field.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

open Replication

variable {K ι : Type} [Field K] [Fintype ι]

def LinearAtMost (U : Submodule K (ι → K)) (w : ℕ) : Prop :=
  ∃ e : ι ≃ Fin (Fintype.card ι), ∀ k : ℕ, cutOrder U {i | (e i).val < k} ≤ w

noncomputable def linearWidth (U : Submodule K (ι → K)) : ℕ :=
  sInf {w | LinearAtMost U w}

def LinearWidthProperties : Prop :=
  ∀ {K ι : Type} [Field K] [Fintype ι] (U : Submodule K (ι → K)),
    LinearAtMost U (linearWidth U) ∧ linearWidth U ≤ Nat.card ι ∧
    linearWidth (dual U) = linearWidth U ∧
    (∀ {κ : Type} [Fintype κ] (e : κ ≃ ι), linearWidth (copies U e) = linearWidth U) ∧
    (∀ (S X : Set ι) [Fintype S],
      cutOrder (project U S) (Subtype.val ⁻¹' X) ≤ cutOrder U X ∧
      cutOrder (sectionSpace U S) (Subtype.val ⁻¹' X) ≤ cutOrder U X) ∧
    (∀ {κ : Type} [Fintype κ] (V : Submodule K (κ → K)), Minor U V →
      linearWidth V ≤ linearWidth U) ∧
    ∀ k : ℕ, k ≤ Nat.card ι → ∃ S : Set ι, Nat.card S = k ∧ cutOrder U S ≤ linearWidth U

end GroupOptimization.GeneralDeltaIP.Binary
