import GeneralDeltaChallenges.ReadoutSeven

/-! # Counting independent obstructions in reverse order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def triangular [Zero X] (f : (Fin n → X) → Bits (Fin n × E)) (g : Fin n → X → Bits E) :=
  ∀ i, g i 0 = 0 ∧ (∀ y, g i y = 0 → y = 0) ∧
    ∀ x : Fin n → X, (∀ j, i < j → x j = 0) → (fun e ↦ f x (i,e)) = g i (x i)

def Diagonal : Prop :=
  ∀ {X E : Type} [Zero X] [Fintype E] {n k : ℕ}
    (f : (Fin n → X) → Bits (Fin n × E)) (g : Fin n → X → Bits E),
    triangular f g → (∀ i, obstructs (g i)) → limited f k → n ≤ k

def repeatsCycle (f : (Fin n → CycleInput) → Bits (Fin n × CycleLabel)) :=
  ∀ (x : Fin n → CycleInput) i, (∀ j, i < j → (x j).1 = 0) →
    ∀ e, f x (i,e) = cycle (x i) e

def ManyCycles : Prop :=
  ∀ {n k : ℕ} (f : (Fin n → CycleInput) → Bits (Fin n × CycleLabel)),
    repeatsCycle f → limited f k → n ≤ k

def repeatsLadder (f : (Fin n → LadderInput) → Bits (Fin n × LadderLabel))
    (p : Fin n → Equiv.Perm (Fin 3)) :=
  ∀ (x : Fin n → LadderInput) i, (∀ j, i < j → (x j).1 = 0) →
    ∀ e, f x (i,e) = ladder (p i) (x i) e

def ManyLadders : Prop :=
  ∀ {n k : ℕ} (f : (Fin n → LadderInput) → Bits (Fin n × LadderLabel)),
    ∀ p, repeatsLadder f p → limited f k → n ≤ k

end GroupOptimization.GeneralDeltaIP.Readout
