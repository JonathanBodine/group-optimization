import GeneralDeltaChallenges.PairDualReading

/-! # Matching bounds on admissible paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def Rows : Prop :=
  ∀ {n : ℕ} {S T : Type} (P : Road n S T) (M : Matching n), path P →
    (Set.range (fun i ↦ complementary P i + complementary P ((opposite M).mate i))).ncard ≤
      (differences P M).ncard * 2

def DotCount : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : I → Bits J),
    (Set.range (fun x i ↦ A i ⬝ᵥ x)).ncard ≤ 2 ^ (Set.range A).ncard

def Discrepancies : Prop :=
  ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T) (M : Matching n),
    path P → (discrepancies P (opposite M)).ncard ≤ 2 ^ ((differences P M).ncard * 2)

def HasPairs (P : Road n S T) (k : ℕ) :=
  ∃ M : Matching n, (breaks M).ncard ≤ k ∧ (differences P M).ncard ≤ k

def Uniform : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {n : ℕ} (P : Road n (Fin h) (Fin h)), path P → admissible P →
    HasPairs P k

def Matched : Prop :=
  ∀ h k : ℕ, ∃ r : ℕ, ∀ {n : ℕ} (P : Road n (Fin h) (Fin h)), path P → admissible P →
    HasPairs P k → n ≤ r

def PadData : Prop :=
  ∀ {n h : ℕ} {S T : Type} [Fintype S] [Fintype T] (P : Road n S T),
    Fintype.card S ≤ h → Fintype.card T ≤ h → path P → admissible P →
    ∃ Q : Road n (Fin h) (Fin h), path Q ∧ admissible Q

def FromPairs : Prop := Uniform → PathBound

end GroupOptimization.GeneralDeltaIP.PairDual
