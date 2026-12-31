import GeneralDeltaChallenges.PortProfile

/-! # Replacing a triangular interface in all full minors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {ι E : Type} [Fintype ι] [DecidableEq ι]

def UseProfile : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {W : Set (Set (ι → ℚ))} {u v : ι → ℚ},
    Profile W u v → ∀ S : Set (ι → ℚ),
      volumes (Set.range (trio u v) ∪ S) = {d | ∃ D ∈ W, d ∈ volumes (D ∪ S)}

def image {ι ι' : Type} (W : Set (Set (ι → ℚ))) (f : (ι → ℚ) →ₗ[ℚ] (ι' → ℚ)) :=
  Set.image (Set.image f) W

def MapProfile : Prop :=
  ∀ {ι ι' : Type} {W : Set (Set (ι → ℚ))} {u v : ι → ℚ},
    Profile W u v → ∀ f : (ι → ℚ) →ₗ[ℚ] (ι' → ℚ), Profile (image W f) (f u) (f v)

def ChannelsProfile : Prop :=
  ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
    {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
    Channels A B u v f g → Profile (Family A B) u v

end GroupOptimization.GeneralDeltaIP.PortMinor
