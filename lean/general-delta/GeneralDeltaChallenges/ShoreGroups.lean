import GeneralDeltaChallenges.ShoreAttempt

/-! # Components of the private space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ}

def stays (Q : Rational n) (X : Set (Fin n)) : Prop :=
  ∀ z ∈ Q, X.indicator z ∈ Q

def same (Q : Rational n) (a b : Fin n) : Prop :=
  ∀ X, stays Q X → (a ∈ X ↔ b ∈ X)

def groupOf (Q : Rational n) (a : Fin n) : Finset (Fin n) :=
  univ.filter (same Q a)

def Component : Prop :=
  ∀ {n : ℕ} (Q : Rational n) (a : Fin n),
    stays Q ↑(groupOf Q a) ∧
    PortSign.linked (dual (segment Q (groupOf Q a) false))

def Related : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {M : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {a b : ∀ i, Fin (n i)}, SP E (fun i ↦ OddPivot.input (M i)) →
    SP E (fun i ↦ .idx (a i)) → SP E (fun i ↦ .idx (b i)) →
    (∀ i, Cap.rho (Cap.rowSpace (M i)) = 1) →
    SP E (fun i ↦ .bit (decide (same (Cap.rowSpace (M i)) (a i) (b i))))

end GroupOptimization.GeneralDeltaIP.Shore
