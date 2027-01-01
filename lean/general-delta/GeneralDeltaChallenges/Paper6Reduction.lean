import GeneralDeltaChallenges.Paper6Host
import GeneralDeltaChallenges.Paper6ChartLift
import GeneralDeltaChallenges.Paper6ArityCode

/-! # Theorem 6.3, local replacement with prescribed boundary potentials

The vertex assignment extends the original sites, with the last original
site allowed to be the ground. The private blocks partition the same
physical labels. Empty blocks may be discarded. The two statements about
the rows are pointwise in the site potentials. In particular the result
is stable under simultaneous replacement and under arbitrary external
sign choices, and zero row combinations have no new degrees of freedom.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open scoped Classical

variable {h m n v : ℕ}

def pin (q : Site m → ℚ) : Fin m → ℚ :=
  fun i ↦ q i.castSucc - q (Fin.last m)

def Input.permits (B : Input h m n) (q : Site m → ℚ) (w : Fin n → ℚ) :=
  w - pin q ᵥ* rat B.exportRows ∈ Cap.rowSpace B.privateRows

structure Wing (v n : ℕ) where
  p : ℕ
  k : ℕ
  d : ℕ
  T : Mat ℤ p n
  A : Mat ℤ d n
  basis : Fin p ⊕ Fin k ≃ Fin n
  sites : Fin (d+1) → Fin (v+1)

def Wing.Valid (U : Wing v n) :=
  U.d ≤ 2 ∧ Injective U.sites ∧ Charts.Ready U.T U.A U.basis

def Wing.realizes (U : Wing v n) (x : Fin (v+1) → ℚ) (w : Fin n → ℚ) :=
  w - ((fun i : Fin U.d ↦ x (U.sites i.castSucc) - x (U.sites i.succ)) ᵥ* rat U.A)
    ∈ Cap.rowSpace U.T

structure Network (m n v : ℕ) where
  original : Site m → Fin (v+1)
  size : Fin n → ℕ
  label : ∀ i, Fin (size i) → Fin n
  piece : ∀ i, Wing v (size i)

def Network.realizes (R : Network m n v) (x : Fin (v+1) → ℚ) (w : Fin n → ℚ) :=
  ∀ i, (R.piece i).realizes x (w ∘ R.label i)

structure Network.Valid (R : Network m n v) (B : Input h m n) : Prop where
  injective : Injective R.original
  partition : Bijective (fun t : Σ i, Fin (R.size i) ↦ R.label t.1 t.2)
  charts : ∀ i, (R.piece i).Valid
  exactRows : ∀ q w, B.permits q w ↔
    ∃ x : Fin (v+1) → ℚ, x ∘ R.original = q ∧ R.realizes x w
  unique : ∀ x y w, x ∘ R.original = y ∘ R.original →
    R.realizes x w → R.realizes y w → x = y

def Replacement : Prop :=
  ∀ {h m n : ℕ} (B : Input h m n), B.Ready →
    ∃ (v : ℕ) (R : Network m n v), R.Valid B

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
