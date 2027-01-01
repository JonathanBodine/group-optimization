import GeneralDeltaChallenges.Paper6Raw
import GeneralDeltaChallenges.Paper6Spectrum

/-! # Theorem 6.3, simultaneous replacement on arbitrary private TU blocks -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open Gain.Reading Stable.Clause
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {h m n v : ℕ}

structure Network.Replaces (R : Network m n v) (B : Raw h m n) : Prop where
  injective : Injective R.original
  partition : Bijective (fun t : Σ i, Fin (R.size i) ↦ R.label t.1 t.2)
  charts : ∀ i, (R.piece i).Valid
  exactRows : ∀ q w, B.permits q w ↔
    ∃ x : Fin (v+1) → ℚ, x ∘ R.original = q ∧ R.realizes x w
  unique : ∀ x y w, x ∘ R.original = y ∘ R.original →
    R.realizes x w → R.realizes y w → x = y

/-- All original site identifications, signs and native columns are left
unchanged. The newly introduced internal sites are private to the block
where they were created. The vector contains *all* changed data. -/
def BatchCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {k : Ω → ℕ}
    {h m n : ∀ i, Fin (k i) → ℕ}
    {B : ∀ i j, Raw (h i j) (m i j) (n i j)},
    BitData src (fun i ↦ .pair (.pair (.idx 1) (.rat 1)) (.vec (k i) fun j ↦ (B i j).data)) →
    (∀ i j, (B i j).Ready) →
    ∃ (v : ∀ i, Fin (k i) → ℕ) (R : ∀ i j, Network (m i j) (n i j) (v i j)),
      BitData src (fun i ↦ .vec (k i) fun j ↦ (R i j).data) ∧
      ∀ i j, (R i j).Replaces (B i j)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
