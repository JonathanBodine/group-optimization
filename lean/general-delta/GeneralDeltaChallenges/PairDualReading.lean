import GeneralDeltaChallenges.PairDualBase

/-! # The two readings of each site and the complementary rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def row (P : Road n S T) (i : Label n) : Bits (Fin n) := fun j ↦ reading P i.1 j i.2

def differences (P : Road n S T) (M : Matching n) :=
  Set.range (fun i ↦ row P i + row P (M.mate i))

def switchSide (i : Label n) : Label n := (i.1,!i.2)

def opposite (M : Matching n) : Matching n where
  mate i := switchSide (M.mate (switchSide i))
  twice := by
    have inv (u : Label n) : switchSide (switchSide u) = u := by simp [switchSide]
    intro i
    simp only [inv,M.twice (switchSide i)]
  diff := by
    have inv (u : Label n) : switchSide (switchSide u) = u := by simp [switchSide]
    intro i eq
    have e := congrArg switchSide eq
    rw [inv] at e
    exact M.diff _ e

def complementary (P : Road n S T) (i : Label n) : Bits (Fin (n+1)) :=
  fun j ↦ integrate (P.base i.1) j + if i.2 = false ∧ i.1 = j then 1 else 0

def against (P : Road n S T) (x : Bits (Fin (n+1))) : Bits (Label n) :=
  fun i ↦ complementary P i ⬝ᵥ x

def Opposite : Prop :=
  ∀ {n : ℕ} (M : Matching n), (breaks (opposite M)).ncard = (breaks M).ncard

def Difference : Prop :=
  ∀ {n : ℕ} {S T : Type} (P : Road n S T), path P → ∀ i (j : Fin n),
    complementary P i j.castSucc + complementary P i j.succ = row P (switchSide i) j

def Orthogonal : Prop :=
  ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T),
    Injective (against P) ∧ (∀ x y, against P (x+y) = against P x + against P y) ∧
      ∀ x y, against P x ⬝ᵥ ends P y 0 = 0

end GroupOptimization.GeneralDeltaIP.PairDual
