import GeneralDeltaChallenges.MarkNetwork

/-! # Disjoint pieces with a common boundary budget -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} [Fintype C]

def minority (e : C → Fin 3 → ι) (S : Set ι) :=
  2 * (side e univ S).card ≤ Fintype.card C

def allowance (s : ℕ) := 20 * (s + 1) ^ 2

/-- The order condition needed for any union of at most s sampled
pieces, and for minority enlargements used to invoke Menger. -/
def Protected (G : Ends ι V) (e : C → Fin 3 → ι) (s d : ℕ)
    (Y : Set ι) (F : Finset C) : Prop :=
  ∀ S : Set ι, Y ⊆ S → Clean e univ S → minority e S →
    ∀ j ≤ s, j ≤ (F ∩ side e univ S).card → width G Y + d * j ≤ width G S

structure Pool (G : Ends ι V) (e : C → Fin 3 → ι) (s d : ℕ)
    (Y : Set ι) (F : Finset C) (L : C → Set ι) : Prop where
  degree : d = 2 ∨ d = 3
  clean : Clean e univ Y
  small : (side e univ Y).card ≤ allowance s
  width_le : width G Y ≤ allowance s
  many : s * (width G Y + 1) + width G Y ≤ F.card
  pieces : ∀ c ∈ F, Clean e univ (L c) ∧ side e univ (L c) = {c} ∧
    Disjoint Y (L c) ∧ width G (Y ∪ L c) = width G Y + d
  separate : ∀ c ∈ F, ∀ b ∈ F, c ≠ b → Disjoint (L c) (L b)
  protect : Protected G e s d Y F
  three : d = 3 → Y = ∅ ∧ ∀ c ∈ F, L c = Set.range (e c)

def ChoosePool : Prop :=
  ∀ s : ℕ, 3 ≤ s → ∃ N : ℕ, ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V),
    N ≤ Fintype.card C → Network G cog e a → ∃ d Y F L, Pool G e s d Y F L

end GroupOptimization.GeneralDeltaIP.Mark
