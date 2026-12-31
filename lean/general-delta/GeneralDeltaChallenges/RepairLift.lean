import GeneralDeltaChallenges.RepairExchange

/-! # Short lifts of elementary words on a projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def Atom (U : Space I) (K : Set I) (x : Bits I) :=
  x ∈ U ∧ ¬ zeroOn K x ∧
    ∀ y ∈ U, ¬ zeroOn K y → support y ∩ K ⊆ support x ∩ K → ∀ i ∈ K, y i = x i

def Frame (U : Space I) (K B : Set I) :=
  B ⊆ K ∧ onto U B ∧ center U B = center U K

def Lift (U : Space I) (K : Set I) (V : Space I) :=
  V ≤ U ∧ sees V K ∧ ∀ x ∈ U, agrees V K x

def ShortReps (U : Space I) (O K : Set I) (m : ℕ) :=
  ∀ x, Atom U K x → ∃ y ∈ U, (∀ i ∈ K, x i = y i) ∧ size O y ≤ m

def ShortFrame (V : Space I) (O K : Set I) (m : ℕ) (B : Set I) :=
  B ⊆ K ∧ chart V B ∧ ∀ i ∈ B, ∀ x, release V B i x → size O x ≤ m

def FrameExists : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (K : Set I), ∃ B, Frame U K B

def FrameAtom : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (K B : Set I), Frame U K B →
    ∀ i ∈ B, ∀ x, release U B i x → Atom U K x

def StartLift : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (m : ℕ),
    ShortReps U O K m → ∃ V, Lift U K V ∧ ∃ B, ShortFrame V O K m B

def SwapFrame : Prop :=
  ∀ {I : Type} [Fintype I] (V : Space I) (B : Set I), chart V B →
    ∀ i ∈ B, ∀ x, release V B i x → ∀ j ∉ B, x j ≠ 0 →
    chart V (insert j (B \ {i})) ∧ ∀ k ∈ insert j (B \ {i}), ∀ y,
      release V (insert j (B \ {i})) k y →
      y = x ∨ release V B k y ∨ release V B k (y + x)

def ShortLift : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (m : ℕ),
    ShortReps U O K m → Large (center U K) O (3*m) →
    ∃ V, Lift U K V ∧ ∀ x, Atom V K x → size O x ≤ m

end GroupOptimization.GeneralDeltaIP.PairRepair
