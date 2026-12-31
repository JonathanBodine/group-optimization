import GeneralDeltaChallenges.MatesBook

/-! # Terminal values with zero discrepancies and zero output -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def defect [Fintype T] (P : Road n S T) (M : Matching n) (x : Bits (Fin (n+1))) :=
  ((fun i ↦ ends P x 0 i + ends P x 0 (M.mate i)),evaluate P.out x)

def primaryValues [Fintype T] (P : Road n S T) (M : Matching n) (x : Bits (Fin (n+1))) :
    Bits (First M) := fun i ↦ ends P x 0 i.val

def DefectLinear : Prop :=
  ∀ {S T : Type} [Fintype T] {n : ℕ} (P : Road n S T) (M : Matching n),
    ∃ (d : Bits (Fin (n+1)) →ₗ[ZMod 2] (Bits (Label n) × Bits S))
      (p : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (First M)),
      (∀ x, d x = defect P M x) ∧ (∀ x, p x = primaryValues P M x) ∧
      Set.InjOn p (LinearMap.ker d)

def DefectSize : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] {n : ℕ} (P : Road n S T) (M : Matching n),
    (Set.range (defect P M)).ncard ≤ (discrepancies P M).ncard * Fintype.card (Bits S)

def Encodable : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] {n : ℕ} (P : Road n S T) (M : Matching n),
    ∃ U : Space (First M), Nat.card ↥(Binary.dual U) ≤ (Set.range (defect P M)).ncard ∧
      ∀ y : Bits (First M), y ∈ U ↔ ∃ x, defect P M x = 0 ∧ primaryValues P M x = y

def Representatives : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] {n d : ℕ} (P : Road n S T) (M : Matching n),
    (Set.range (defect P M)).ncard ≤ d →
    ∃ f : Fin d → Bits (Fin (n+1)),
      (∀ x, ∃ t, defect P M (f t) = defect P M x) ∧ (∀ t, defect P M (f t) = 0 → f t = 0)

end GroupOptimization.GeneralDeltaIP.Mates
