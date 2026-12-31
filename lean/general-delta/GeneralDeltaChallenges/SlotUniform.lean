import GeneralDeltaChallenges.SlotActive

/-! # Disambiguating covers with a repeated bipartition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s m k : ℕ} {g : Fin m → Fin k} {α : Type} {x : Fin s → Fin m → α}
    {A : Finset (Fin k)} {u : Fin k} {i j : Fin s}

def sameOn {β : Type} (B : Finset (Fin m)) (y : Fin m → α) (z : Fin m → β) :=
  ∀ a ∈ B, ∀ b ∈ B, y a = y b ↔ z a = z b

def splitOn (B : Finset (Fin m)) (y : Fin m → α) :=
  varies B y ∧ ∃ p q, ∀ t ∈ B, y t = p ∨ y t = q

def Ambiguity : Prop :=
  ∀ {m : ℕ} {α : Type} {B : Finset (Fin m)} {y z : Fin m → α} {p p' : α},
    varies B y → varies B z → aimed B y z p → aimed B y z p' → p ≠ p' →
    splitOn B y ∧ sameOn B y z

def pointsTo (B : Finset (Fin m)) (R S : Fin m → Fin m → Prop) (a : Fin m) :=
  ∃ q ∈ B, ∀ j ∈ B, R j a ∨ S j q

def copies (B : Finset (Fin m)) (R S : Fin m → Fin m → Prop) (d : Fin m) :=
  let C := B.filter (pointsTo B R S)
  if d ∈ C then d else if h : C.Nonempty then C.min' h else d

def ker (y : Fin m → α) (a b : Fin m) := y a = y b

def resolved (g : Fin m → Fin k) (x y : Fin s → Fin m → α)
    (A : Finset (Fin k)) (u : Fin k) :=
  (∃ a ∈ carrier g A, ∀ i ∈ occurs g x A, ∀ j, g j = u → y i j = x i a) ∨
  ∃ L : Fin s, ∃ d ∈ carrier g A, ∀ i ∈ occurs g x A, ∀ j, g j = u →
    y i j = x i (copies (carrier g A) (ker (x i)) (ker (x L)) d)

def Uniform : Prop :=
  ∀ {s m k : ℕ} {α : Type} (g : Fin m → Fin k) (x : Fin s → Fin m → α),
    compatible univ x → directed g x →
    ∃ y, compatible univ y ∧ (∀ i, move g (x i) (y i)) ∧
      ∀ A : Finset (Fin k), A.Nonempty → (occurs g x A).Nonempty →
        ∀ u, u ∉ A → resolved g x y A u

end GroupOptimization.GeneralDeltaIP.PathSlots
