import GeneralDeltaChallenges.PathSlotTable

/-! # Activity patterns and the directions of inactive groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s m k : ℕ} {g : Fin m → Fin k} {α : Type} {x : Fin s → Fin m → α}
    {A : Finset (Fin k)} {u : Fin k} {i j : Fin s}

def active (g : Fin m → Fin k) (v : Fin m → α) : Finset (Fin k) :=
  {u | ∃ j l, g j = u ∧ g l = u ∧ v j ≠ v l}

def carrier (g : Fin m → Fin k) (A : Finset (Fin k)) := univ.filter fun j ↦ g j ∈ A

def occurs (g : Fin m → Fin k) (x : Fin s → Fin m → α) (A : Finset (Fin k)) :=
  univ.filter fun i ↦ active g (x i) = A

def varies (B : Finset (Fin m)) (y : Fin m → α) :=
  ∃ a ∈ B, ∃ b ∈ B, y a ≠ y b

def aimed (B : Finset (Fin m)) (y z : Fin m → α) (p : α) :=
  ∃ q, ∀ a ∈ B, y a = p ∨ z a = q

def toward (g : Fin m → Fin k) (x : Fin s → Fin m → α) (A : Finset (Fin k)) (u : Fin k) :=
  (∃ a ∈ carrier g A, ∀ i ∈ occurs g x A, ∀ j, g j = u → x i j = x i a) ∨
  ∃ L, varies (carrier g A) (x L) ∧ ∀ i ∈ occurs g x A,
    ∀ j, g j = u → aimed (carrier g A) (x i) (x L) (x i j)

def directed (g : Fin m → Fin k) (x : Fin s → Fin m → α) :=
  ∀ A : Finset (Fin k), A.Nonempty → (occurs g x A).Nonempty → ∀ u, u ∉ A → toward g x A u

def move (g : Fin m → Fin k) (y z : Fin m → α) :=
  (∀ j, ∃ a, z j = y a) ∧ (∀ j, g j ∈ active g y → z j = y j) ∧
    ∀ j l, g j = g l → y j = y l → z j = z l

def Direct : Prop :=
  ∀ {s m k : ℕ} {α : Type} (g : Fin m → Fin k) (x : Fin s → Fin m → α),
    compatible univ x → ∃ y, compatible univ y ∧ directed g y ∧ ∀ i, move g (x i) (y i)

def Anchors : Prop :=
  ∀ {s m k : ℕ} {α : Type} {g : Fin m → Fin k} {x : Fin s → Fin m → α},
    compatible univ x → ∀ A, (occurs g x A).Nonempty → A.Nonempty →
    ∃ L ∈ occurs g x A, ∃ a : Fin k → Fin m,
      (∀ u ∈ A, g (a u) = u) ∧
      ∀ i ∈ occurs g x A, i ≠ L → ∀ u ∈ A, ∀ v ∈ A, x i (a u) = x i (a v)

end GroupOptimization.GeneralDeltaIP.PathSlots
