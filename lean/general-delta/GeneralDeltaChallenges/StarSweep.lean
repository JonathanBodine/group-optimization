import GeneralDeltaChallenges.StarTrial

/-! # Computing disjoint deletion sets by bounded iteration -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {N m r D k : ℕ} {a z : Fin N → Fin m} {H : Matrix (Fin r) (Fin N) ℤ}
    {T B : Finset (Fin m)} {v : Fin m} {Y O : Set (Fin N)} {e f : Fin N}

def failures (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B T : Finset (Fin m)) : Finset (Fin m) :=
  {v | v ∉ B ∪ T ∧ ¬ accepts H (domain (star a z) T) (star a z v)}

def step (T F : Finset (Fin m)) : Finset (Fin m) :=
  if h : F.Nonempty then insert (F.min' h) T else T

def sweep (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => ∅
  | j+1 => let T := sweep H a z B j; step T (failures H a z B T)

def Sweep : Prop :=
  ∀ {N m r D k : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
    rho (Cap.rowSpace H) ≤ D → distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
    ∀ B : Finset (Fin m),
    let T := sweep H a z B (D * budget D k)
    Disjoint T B ∧ T.card ≤ D * budget D k ∧ failures H a z B T = ∅

def sequence (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m) (c : ℕ) :
    (h : ℕ) → Fin h → Finset (Fin m)
  | 0 => Fin.elim0
  | h+1 => let A := sequence H a z c h; Fin.cons (sweep H a z (removed A) c) A

def row (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m) (T S : Finset (Fin m))
    (v : Fin m) : Fin N → ℚ :=
  if v ∈ S then 0 else trial H (domain (star a z) T) (star a z v)

def charts (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    {h : ℕ} (A : Fin h → Finset (Fin m)) := fun i ↦ row H a z (A i) (removed A)

def Charts : Prop :=
  ∀ {N m r D k : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
    rho (Cap.rowSpace H) ≤ D → distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
    ∀ h : ℕ, let A := sequence H a z (D * budget D k) h
             Atlas (Cap.rowSpace H) a z A (charts H a z A) (D * budget D k)

end GroupOptimization.GeneralDeltaIP.StarCode
