import GeneralDeltaChallenges.Record

/-! # Finite comparison profiles for a panel

In the replacement argument of c9bda9ed600fb6d0, the private rank and
label type may vary. Each profile records the panel itself through its
residual columns, and a set of comparison data at each allowed trace rank.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Panel

abbrev Determinants (t : ℕ) := Set (Set (Fin t → ℚ))

abbrev Datum (t b : ℕ) :=
  ℕ × Determinants b × Submodule (ZMod 2) ((Fin t → ZMod 2) × (Fin b → ZMod 2))

variable {X : Type} {t b : ℕ}

def datum (P : Panel X t) (R : Panel X b) : Datum t b :=
  (Binary.codimSum P.side.privateSpace R.side.privateSpace,
    Schur.records R.A R.B, Trace.pairs P.side R.side)

def candidates (P : Panel X t) (b : ℕ) : Set (Datum t b) :=
  {d | ∃ R : Panel X b, R.Bounded 1 ∧
    Binary.codimSum P.side.privateSpace R.side.privateSpace ≤ t ∧ P.datum R = d}

abbrev Profile (t : ℕ) :=
  Determinants t × (∀ b : Fin (4 * t + 1), Set (Datum t b.val))

def profile (P : Panel X t) : Profile t :=
  (Schur.records P.A P.B, fun b ↦ P.candidates b.val)

def ProfileFinite : Prop :=
  ∀ D t : ℕ, {r : Profile t | ∃ (X : Type) (P : Panel X t),
    P.Bounded D ∧ P.profile = r}.Finite

end GroupOptimization.GeneralDeltaIP.Panel
