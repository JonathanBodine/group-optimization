import GeneralDeltaChallenges.StarTest

/-! # A test on original labels without reindexing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {N m r D k : ℕ} {a z : Fin N → Fin m} {H : Matrix (Fin r) (Fin N) ℤ}
    {T B : Finset (Fin m)} {v : Fin m} {Y O : Set (Fin N)} {e f : Fin N}

def partner (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)) (e f : Fin N) :=
  f ∈ Y ∧ f ∈ S ∧ (test H (Y \ S) e f false ∨ test H (Y \ S) e f true)

def positive (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)) (e : Fin N) :=
  ∃ f, partner H Y S e f ∧ (∀ j, partner H Y S e j → f ≤ j) ∧ test H (Y \ S) e f false

def trial (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)) (e : Fin N) : ℚ :=
  if e ∈ S then (if positive H Y S e then 1 else -1) else 0

def accepts (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)) :=
  restrictCoords ℚ Y (trial H Y S) ∈ project (Cap.rowSpace H) Y

def SameSign : Prop :=
  ∀ {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)),
    let U := (Subtype.val : Y → Fin N) ⁻¹' S
    let W := sectionSpace (project (Cap.rowSpace H) Y) U
    ∀ e : U, trial H Y S e.val.val = sign W e

def Pass : Prop :=
  ∀ {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (Y : Set (Fin N)) (v : Fin m),
    clean (project (Cap.rowSpace H) Y) (project (tension (ZMod 2) a z) Y)
      ((Subtype.val : Y → Fin N) ⁻¹' star a z v) → accepts H Y (star a z v)

end GroupOptimization.GeneralDeltaIP.StarCode
