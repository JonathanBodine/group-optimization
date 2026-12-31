import GeneralDeltaChallenges.PatchworkFlags

/-! # Reassembling words independently on the physical summands -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision

variable {E I F V H : Type} {a z : E → V} {T : Relations.Rel F V}
    {q : F → H} {o : V} {N : I → Set V} {M : I → Set H} {L : I → Set E}

def Paste : Prop :=
  ∀ {F V H : Type} [Fintype F] [Fintype V] [Fintype H] (T : Relations.Rel F V) (q : F → H),
    Faithful T → Supports T q →
    ∀ (w : Bits F) (u : Bits V),
    (∀ h, ∃ x ∈ dual T, (∀ e, q e = h → x (.inl e) = w e) ∧
      (∀ v, meets T q h v → x (.inr v) = u v)) →
      Sum.elim w u ∈ dual T

def Ground : Prop :=
  ∀ {F V E : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V) (a z : E → V) (o : V),
    EvenMarks T → ∀ x ∈ display a z T,
      ∃ u : Bits V, u o = 0 ∧ Sum.elim (phys F E x) u ∈ dual T ∧
        diff (ZMod 2) a z u = marks F E x

end GroupOptimization.GeneralDeltaIP.Patchwork
