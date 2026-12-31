import GeneralDeltaChallenges.ForestPick

/-! # Computing switches by finite products along the parent paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)}

def paint (M : Fin m → Fin N → ℚ) (e : Fin N) (v : Fin m) : ℚ :=
  if M v e = -1 then -1 else 1

def factor (a z : Fin N → Fin m) (M : Fin m → Fin N → ℚ) (e : Fin N) :=
  -(paint M e (a e) * paint M e (z e))

def jump (a z : Fin N → Fin m) (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ)
    (v : Fin m) : ℚ := ∏ e ∈ J v, factor a z M e

def turn (T : ForestLift.Tree (Fin m)) (c : Fin m → ℚ) (v : Fin m) :=
  ∏ t ∈ (T.P v).toFinset, c t

def scale (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ)
    (w : Fin m → ℚ) (v : Fin m) :=
  ∏ e ∈ J v, w v * paint M e v

def tip (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m) (M : Fin m → Fin N → ℚ)
    (w : Fin m → ℚ) (e : Fin N) :=
  if a e ∈ live T then w (a e) * paint M e (a e)
  else if z e ∈ live T then w (z e) * paint M e (z e)
  else 1

def SignProduct : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {p : ∀ i, Fin (n i) → ℚ} {S : ∀ i, Finset (Fin (n i))},
    SP E (fun i ↦ .rats (p i)) → SP E (fun i ↦ .mask (S i)) →
    (∀ i e, polarity (p i e)) → SP E (fun i ↦ .rat (∏ e ∈ S i, p i e))

def Turn : Prop :=
  ∀ {m : ℕ} (T : ForestLift.Tree (Fin m)) (c : Fin m → ℚ), (∀ v, polarity (c v)) →
    (∀ v, polarity (turn T c v)) ∧
      ∀ v ∈ live T, turn T c v = c v * turn T c (T.up v)

end GroupOptimization.GeneralDeltaIP.ForestCode
