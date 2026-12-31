import GeneralDeltaChallenges.ForestTerminal

/-! # Testing membership in the correction space using rational rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

def corrections (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (s : Fin m → ℚ) :
    Fin m → Fin m → ℚ :=
  fun v ↦ if v ∈ K then term s (T.P v) 1 else 0

def stacked (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (s t : Fin m → ℚ) :
    Matrix (Fin (m + m)) (Fin m) ℚ :=
  Matrix.of (Fin.append (corrections T K s) (corrections T K t))

def Correction : Prop :=
  ∀ {m : ℕ} (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (s t : Fin m → ℚ),
    correction T K s ⊔ correction T K t = Submodule.span ℚ (Set.range (stacked T K s t).row)

def CorrectionCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {K : ∀ i, Finset (Fin (m i))}
    {s t x : ∀ i, Fin (m i) → ℚ}, Known E T → SP E (fun i ↦ .mask (K i)) →
    SP E (fun i ↦ .rats (s i)) → SP E (fun i ↦ .rats (t i)) → SP E (fun i ↦ .rats (x i)) →
    SP E (fun i ↦ .bit (decide (x i ∈ correction (T i) (K i) (s i) ⊔
      correction (T i) (K i) (t i))))

end GroupOptimization.GeneralDeltaIP.ForestCode
