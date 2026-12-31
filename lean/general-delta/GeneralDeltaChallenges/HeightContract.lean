import GeneralDeltaChallenges.HeightTests
import GeneralDeltaChallenges.MirrorContraction

/-! # Identifying equal signed heights after zero pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

namespace Atlas

variable (D : Atlas n)

def live (F : Finset (Fin n)) (j : D.J) := F.filter fun i ↦ D.z j i ≠ 0

def Clean (F : Finset (Fin n)) :=
  ∀ j, D.live F j = ∅ → D.left j = D.right j

def Killed (F : Finset (Fin n)) (v : D.V) :=
  ∀ x p, On F x → D.Realizes x p → p v = 0

def Forced (F : Finset (Fin n)) (v : D.V) :=
  ∀ p, D.Odd p → (∀ j, D.live F j = ∅ → D.value j p = 0) → p v = 0

end Atlas

/-- Every equality with no active position becomes an identity. Coordinates
and equation generators are unchanged. -/
def Contract : Prop :=
  ∀ {n k H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ) (F : Finset (Fin n)),
    D.Valid → D.Presents U F → D.Bounded F H →
    ∃ (E : Atlas n) (π : D.V → E.V), E.Valid ∧ E.Clean F ∧ E.Presents U F ∧ E.Bounded F H ∧
      D.G.Contraction E.G π ∧ ∀ v, D.Forced F v → E.G.rev (π v) = π v

end GroupOptimization.GeneralDeltaIP.Terrain
