import GeneralDeltaChallenges.PortExport

/-! # Integral readers for the two coefficient rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

variable {L : Type} [Fintype L] {r t : ℕ}

structure Board (L : Type) (r : ℕ) where
  T : Matrix (Fin r) L ℤ
  a : L → ℤ
  b : L → ℤ
  x : L → ℤ
  y : L → ℤ

/-- Active channels can be read independently by integral kernel vectors.
An inactive channel has both row and reader zero. -/
structure Board.Valid (B : Board L r) : Prop where
  linked : linked (dual (Cap.rowSpace B.T))
  model : ∀ {t : ℕ} (u v : Fin t → ℚ), (B.a = 0 → u = 0) → (B.b = 0 → v = 0) →
    Given B.T B.a B.b u v
  kerX : B.T *ᵥ B.x = 0
  kerY : B.T *ᵥ B.y = 0
  apart : B.b ⬝ᵥ B.x = 0 ∧ B.a ⬝ᵥ B.y = 0
  left : (B.a = 0 ∧ B.x = 0) ∨ B.a ⬝ᵥ B.x = 1
  right : (B.b = 0 ∧ B.y = 0) ∨ B.b ⬝ᵥ B.y = 1

def Reader : Prop :=
  ∀ {L : Type} [Fintype L] {r t : ℕ} {T : Matrix (Fin r) L ℤ} {a b : L → ℤ} {u v : Fin t → ℚ},
    Given T a b u v → linked (dual (Cap.rowSpace T)) →
    ∃ x y, Board.Valid (⟨T,a,b,x,y⟩ : Board L r)

def express (K : Type) [CommRing K] (B : Board L r) (w : L → K) : L → K :=
  let s := w ⬝ᵥ (fun j ↦ (B.x j : K))
  let t := w ⬝ᵥ (fun j ↦ (B.y j : K))
  fun j ↦ s * (B.a j : K) + t * (B.b j : K)

def spanRows (K : Type) [CommRing K] (T : Matrix (Fin r) L ℤ) :=
  Submodule.span K (Set.range (T.map (Int.castRingHom K)).row)

def ReadBlock : Prop :=
  ∀ {K : Type} [Field K] {L : Type} [Fintype L] {r : ℕ} {B : Board L r},
    B.Valid → ∀ w ∈ spanRows K (twin B.T B.a B.b),
    w - express K B w ∈ spanRows K B.T

end GroupOptimization.GeneralDeltaIP.PortMap
