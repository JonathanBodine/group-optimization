import GeneralDeltaChallenges.ActualSearch
import GeneralDeltaChallenges.DisplayIP

/-! # Realizing a binary matrix with at most two ones per row -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading Actual Subdivision StarRepair
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {N m n p r D k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {I : Instance}

def support (w : Fin n → ℤ) : Finset (Fin n) := {j | w j ≠ 0}

def sites (w : Fin n → ℤ) := (support w).image Fin.castSucc

def left (w : Fin n → ℤ) := ForestCode.prefer (Fin.last n) (sites w)

def right (w : Fin n → ℤ) :=
  ForestCode.prefer (Fin.last n) ((sites w).erase (left w))

def head (A : Matrix (Fin m) (Fin n) ℤ) (e : Fin m) := left (A e)

def tail (A : Matrix (Fin m) (Fin n) ℤ) (e : Fin m) := right (A e)

def Endpoints : Prop :=
  ∀ {n : ℕ} (w : Fin n → ℤ), Simple w → ∀ j : Fin n,
    (w j : ZMod 2) =
      if left w ≠ right w ∧ (left w = j.castSucc ∨ right w = j.castSucc) then 1 else 0

def Realization : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ e, Simple (A e)) →
    readings (ZMod 2) A = tension (ZMod 2) (head A) (tail A)

def EndpointsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ},
    SP E (fun i ↦ .integerMatrix (A i)) →
    SP E (fun i ↦ Path.labels (head (A i))) ∧
    SP E (fun i ↦ Path.labels (tail (A i)))

end GroupOptimization.GeneralDeltaIP.GraphGuide
