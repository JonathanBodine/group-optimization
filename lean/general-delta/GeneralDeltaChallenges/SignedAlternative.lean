import GeneralDeltaChallenges.SignedCollapse

/-! # Clique branches and the obstruction from an extra matching -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

/-- The roots that remain after a small deletion lie in a set closed
under all simple paths of the remaining signed graph. -/
def Alternative : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V)
    (C : I → Set V) (r : I → V) (k : ℕ), Rooted G C r →
    10*k + 2 ≤ Fintype.card I → Extra G k ∨
    ∃ H : Set V, H.ncard < 8*k ∧ ∃ B ⊆ Hᶜ, ∃ p, Closed G Hᶜ B ∧ Balanced G B p ∧
      ∀ i, r i ∉ H → r i ∈ B

/-- Two networks have the same set of unlabelled adjacencies. -/
def Parallel (G H : Net V) :=
  ∀ x y, (∃ b, G.adj x y b) ↔ ∃ b, H.adj x y b

def ParallelClosure : Prop :=
  ∀ {V : Type} (G H : Net V), Parallel G H → ∀ D B, Closed G D B → Closed H D B

def Full (G : Net V) (C : I → Set V) : Prop :=
  (∀ i, (C i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
  (∀ i, Connected G (C i)) ∧ ∀ i j, i ≠ j → ∃ b, Joins G (C i) (C j) b

def LineUp : Prop :=
  ∀ {V I R : Type} [Fintype V] (G : Net V) (H : R → Net V) (C : I → Set V),
    (∀ β, Parallel G (H β)) → Full G C →
    ∃ (J : Net V) (p : R → V → ZMod 2), J.Sub G ∧
      (∀ i, Connected J (C i)) ∧
      (∀ x y b, J.adj x y b → ∀ β, ((H β).shift (p β)).adj x y 0)

def Normalize : Prop :=
  ∀ a m : ℕ, ∃ n : ℕ, ∀ {V : Type} [Fintype V] (G : Net V) (H : Fin a → Net V)
    (C : Fin n → Set V), (∀ β, Parallel G (H β)) → Full G C →
    ∃ (D : Fin m → Set V) (r : Fin m → V) (p : Fin a → V → ZMod 2),
      (∀ β, Rooted ((H β).shift (p β)) D r) ∧
      ∀ j, ∃ i, r j ∈ C i ∧ C i ⊆ D j

end GroupOptimization.GeneralDeltaIP.Signed
