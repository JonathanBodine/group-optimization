import GeneralDeltaChallenges.WiringChecks

/-! # Combining a consecutive pair of endpoints on one shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wiring

open Finset Function
open scoped Classical

open Relations Anchors Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def together (a b : State (n+1)) : Bits (Label n) :=
  fun i ↦ if i.2 then b i.1 else a i.1

def realizesPanel (U : Kit (n+1)) (D : Anchors.Panel n) :=
  U.allows (fun a b ↦ agrees D (together a b))

def gap (D : Anchors.Panel n) (t : Bool) (i j : Fin (n+1)) :=
  i < j ∧ (i,t) ∈ D.bulk ∧ (j,t) ∈ D.bulk ∧ (j,t) ∉ D.pins ∧
    ∀ l, i < l → l < j → (l,t) ∉ D.bulk ∪ D.pins

def Gap : Prop :=
  ∀ {n : ℕ} (D : Anchors.Panel n), 2*(D.pins.ncard+1) < D.bulk.ncard →
    ∃ t i j, gap D t i j

def omitEnd (D : Anchors.Panel n) (l : Label n) : Anchors.Panel n :=
  { D with bulk := D.bulk \ {l} }

def Merge : Prop :=
  ∀ {n : ℕ} (U : Kit (n+1)) (D : Anchors.Panel n) (t : Bool) (i j : Fin (n+1)),
    gap D t i j → realizesPanel U (omitEnd D (j,t)) → realizesPanel U D

def SmallPanel : Prop :=
  ∀ {n k : ℕ} (U : Kit (n+1)), k < n+1 → arbitrary U k →
    ∀ (D : Anchors.Panel n), (D.bulk ∪ D.pins).ncard ≤ k → realizesPanel U D

def Panels : Prop :=
  ∀ {n k : ℕ} (U : Kit (n+1)), 3*k+2 < n+1 → swaps U (3*k+2) →
    ∀ D : Anchors.Panel n, D.pins.ncard ≤ k → realizesPanel U D

end GroupOptimization.GeneralDeltaIP.Wiring
