import GeneralDeltaChallenges.MatesTag

/-! # Omitted primary labels and the preceding retained values -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def shore (g : Label n → Label m) (b : Bool) (i : Fin (n+1)) := (g (i,b)).1

def holes (N : Matching m) (g : Label n → Label m) (b : Bool) : Set (Fin m) :=
  {i | primary N (i.succ,b) ∧ (i.succ,b) ∉ Set.range g}

def joined (N : Matching m) (g : Label n → Label m) (v : Bits (Label m)) :=
  ∀ b, ∀ i ∈ holes N g b, v (i.castSucc,b) = v (i.succ,b)

def Shores : Prop :=
  ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
    Aligned M N g → Injective g ∧ (∀ i, primary N (g i) ↔ primary M i) ∧
    (∀ b, StrictMono (shore g b)) ∧ (∀ b i, g (i,b) = (shore g b i,b)) ∧
    ∀ b j, (j,b) ∈ Set.range g ↔ j ∈ Set.range (shore g b)

def Fill : Prop :=
  ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
    Aligned M N g → ∀ v : Bits (Label m), ∃ w : Bits (Label m),
    (∀ i, w (g i) = v (g i)) ∧
    (∀ b (i : Fin m), (i.succ,b) ∉ Set.range g → w (i.castSucc,b) = w (i.succ,b)) ∧
    (joined N g v → ∀ i, primary N i → w i = v i)

def Anchors : Prop :=
  ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
    Aligned M N g → (∀ b, ∀ i ∈ holes N g b, primary N (i.castSucc,b)) ∧
    ∀ v : Bits (Label m), joined N g v → v ∘ g = 0 → ∀ i, primary N i → v i = 0

end GroupOptimization.GeneralDeltaIP.Mates
