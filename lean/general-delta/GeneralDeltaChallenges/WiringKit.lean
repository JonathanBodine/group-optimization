import GeneralDeltaChallenges.AnchorsPanel
import GeneralDeltaChallenges.SignalCopy

/-! # A calculus for moving and testing site values -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wiring

open Finset Function
open scoped Classical

open Relations Anchors Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev State (n : ℕ) := Bits (Fin n)
abbrev Test (n : ℕ) := State n → State n → Prop

structure Kit (n : ℕ) where
  moves : Test n → Prop
  allows : Test n → Prop
  same : moves (fun a b ↦ b = a)
  weak : ∀ {f g}, moves f → (∀ a b, f a b → g a b) → moves g
  chain : ∀ {f g}, moves f → moves g → moves (fun a b ↦ ∃ c, f a c ∧ g c b)
  copy : ∀ i j : Fin n, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
    moves (fun a b ↦ b = a ∘ overwrite i j)
  direct : ∀ D : Set (Fin n), D.ncard < n → allows (fun a b ↦ ∀ i ∈ D, a i = b i)
  mirror : ∀ {q}, allows q → allows (fun a b ↦ q b a)
  pull : ∀ {f q r}, moves f → allows q →
    (∀ a b c, f a b → (q b c ↔ r a c)) → allows r
  guard : ∀ {q}, allows q → ∀ i j : Fin n, i.val+1 = j.val →
    allows (fun a b ↦ a i = a j ∧ q a b)

def sends (U : Kit n) (p q : I → Fin n) :=
  U.moves (fun a b ↦ ∀ i, b (q i) = a (p i))

def arbitrary (U : Kit n) (k : ℕ) :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ k → ∀ p q : I → Fin n,
    Injective p → Injective q → sends U p q

def swaps (U : Kit n) (k : ℕ) :=
  ∀ (m : ℕ), m ≤ k → ∀ i j : Fin m, i.val + 1 = j.val →
    ∃ p : Fin m → Fin n, StrictMono p ∧ sends U p (p ∘ Equiv.swap i j)

def Copies : Prop :=
  ∀ {n : ℕ} (U : Kit n) (i j : Fin n),
    ∃ f : Fin n → Fin n, U.moves (fun a b ↦ b = a ∘ f) ∧ f i = j ∧
      ∀ t, t = j ∨ t < min i j ∨ max i j < t → f t = t

def Relocate : Prop :=
  ∀ {n : ℕ} (U : Kit n) {m : ℕ} (p q : Fin m → Fin n), StrictMono p → StrictMono q →
    sends U p q

def Permute : Prop :=
  ∀ {n k : ℕ} (U : Kit n), swaps U k → arbitrary U k

end GroupOptimization.GeneralDeltaIP.Wiring
