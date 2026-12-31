import GeneralDeltaChallenges.ShoreDual

/-! # Searching both orientations of the rational space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ}

def twoSided (L : Rational n) (S : Family n) (k : ℕ) :=
  covering L S k ∨ covering (dual L) S k

def Coarse : Prop :=
  ∀ h k {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
    (∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i) ∧ Cap.rho (Cap.rowSpace (H i)) ≤ h) →
    BitRun src (fun i ↦ answer h k (Cap.rowSpace (H i)) (S i))

def polar (p : Bool) (L : Rational n) := if p then dual L else L

def nearby (h k : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ (p : Bool) (X : Rational n) (z : Value), distance (polar p L) X ≤ radius h k ∧
    supplied (exponent h k) n X z ∧ y = .pair (.bit p) z

def Both : Prop :=
  ∀ h k {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
    (∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i) ∧
      Cap.rho (Cap.rowSpace (H i)) ≤ h ∧ twoSided (Cap.rowSpace (H i)) (S i) k) →
    BitRun src (fun i ↦ nearby h k _ (Cap.rowSpace (H i)))

end GroupOptimization.GeneralDeltaIP.Shore
