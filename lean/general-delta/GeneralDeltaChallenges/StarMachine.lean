import GeneralDeltaChallenges.StarSweep
import GeneralDeltaChallenges.Subdivision
import GroupOptimization.Minimization.Programs

/-! # Uniform chart construction from endpoint lists and integer equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r D k : ℕ} {a z : Fin N → Fin m} {H : Matrix (Fin r) (Fin N) ℤ}
    {T B : Finset (Fin m)} {v : Fin m} {Y O : Set (Fin N)} {e f : Fin N}

def pack (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m) :=
  Value.pair (.idx m) (.pair (.integerMatrix H) (.pair (Path.labels a) (Path.labels z)))

def makeChart (M : Fin m → Fin N → ℚ) := Value.vec m fun i ↦ .rats (M i)

def BuildCharts : Prop :=
  ∀ (c h : ℕ) {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)},
    SP E (fun i ↦ pack (H i) (a i) (z i)) →
    let A := fun i ↦ sequence (H i) (a i) (z i) c h
    SP E (fun i ↦ .mask (removed (A i))) ∧
      ∀ j : Fin h, SP E (fun i ↦ .mask (A i j)) ∧
        SP E (fun i ↦ makeChart (charts (H i) (a i) (z i) (A i) j))

end GroupOptimization.GeneralDeltaIP.StarCode
