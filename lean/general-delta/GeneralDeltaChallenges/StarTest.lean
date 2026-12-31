import GeneralDeltaChallenges.StarAnchor

/-! # Linear tests for signed equality and projected membership -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {N m r D k : ℕ} {a z : Fin N → Fin m} {H : Matrix (Fin r) (Fin N) ℤ}
    {T B : Finset (Fin m)} {v : Fin m} {Y O : Set (Fin N)} {e f : Fin N}

def freeze (L : Submodule ℚ (Fin N → ℚ)) (O : Set (Fin N)) :=
  {x | x ∈ L ∧ ∀ i ∈ O, x i = 0}

def test (H : Matrix (Fin r) (Fin N) ℤ) (O : Set (Fin N)) (e f : Fin N) (b : Bool) :=
  ∀ x ∈ freeze (Cap.rowSpace H) O, x e = if b then -x f else x f

def clip (Y : Set (Fin N)) (x : Fin N → ℚ) : Fin N → ℚ :=
  fun i ↦ if i ∈ Y then x i else 0

def cutRows (Y : Set (Fin N)) (H : Matrix (Fin r) (Fin N) ℤ) :=
  Matrix.of fun j ↦ clip Y ((overQ H).row j)

def cutCols (O : Set (Fin N)) (H : Matrix (Fin r) (Fin N) ℤ) :=
  Matrix.of fun i ↦ if i ∈ O then (overQ H).col i else 0

def checkVec (H : Matrix (Fin r) (Fin N) ℤ) (e f : Fin N) (b : Bool) :=
  (overQ H).col e - if b then -(overQ H).col f else (overQ H).col f

def TestSpan : Prop :=
  ∀ {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (O : Set (Fin N))
    (e f : Fin N) (b : Bool), test H O e f b ↔
    checkVec H e f b ∈ Submodule.span ℚ (Set.range (cutCols O H).row)

def CheckProjection : Prop :=
  ∀ {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (Y : Set (Fin N)) (x : Fin N → ℚ),
    restrictCoords ℚ Y x ∈ project (Cap.rowSpace H) Y ↔
      clip Y x ∈ Submodule.span ℚ (Set.range (cutRows Y H).row)

end GroupOptimization.GeneralDeltaIP.StarCode
