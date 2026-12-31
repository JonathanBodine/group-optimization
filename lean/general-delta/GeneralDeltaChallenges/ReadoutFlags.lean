import GeneralDeltaChallenges.DeviceExtract
import GeneralDeltaChallenges.CliqueFano

/-! # Nonregularity of parametrized binary readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def presents (U : Space E) (f : X → Bits E) :=
  ∀ z, z ∈ U ↔ ∃ x, f x = z

def limited [Fintype E] (f : X → Bits E) (k : ℕ) :=
  ∃ U : Space E, presents U f ∧ nonregularity U ≤ k

def zeroAt (f : X → Bits E) (A : Set E) (x : X) := ∀ e ∈ A, f x e = 0

def extracts (f : X → Bits E) (g : Y → Bits M) :=
  ∃ (A : Set E) (i : M → E),
    (∀ x, zeroAt f A x → ∃ y, f x ∘ i = g y) ∧
    ∀ y, ∃ x, zeroAt f A x ∧ f x ∘ i = g y

def CopyFlags : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (P : Set E) (i : M → E),
    nonregularity (copies (center U P) i) ≤ nonregularity U

def Inherit : Prop :=
  ∀ {X Y E M : Type} [Fintype E] [Fintype M] (f : X → Bits E) (g : Y → Bits M),
    extracts f g → ∀ k, limited f k → limited g k

def obstructs [Fintype E] (f : X → Bits E) := ¬ limited f 0

def layer (f : X → Bits E) (p : Fin n → M → E) (i : Fin n) :=
  fun x : {x : X // ∀ j, i < j → ∀ a, f x (p j a) = 0} ↦ f x.val ∘ p i

def Count : Prop :=
  ∀ {X E M : Type} [Fintype E] [Fintype M] {n k : ℕ} (f : X → Bits E)
    (p : Fin n → M → E), limited f k → (∀ i, obstructs (layer f p i)) → n ≤ k

end GroupOptimization.GeneralDeltaIP.Readout
