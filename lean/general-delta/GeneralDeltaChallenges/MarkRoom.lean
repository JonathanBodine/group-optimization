import GeneralDeltaChallenges.MarkStage

/-! # Assembling the groups while retaining the original marked edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {n : ℕ}

structure Rooms (G : Ends ι V) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (τ : Fin n → C) (W : Set V) (R : Fin n → Set V) : Prop where
  inj : Injective τ
  small : W.Subsingleton
  share : ∀ i j, i ≠ j → R i ∩ R j ⊆ W
  clear : ∀ i u, IsStar G (e (τ i)) u (a (τ i)) → ∀ j, u ∉ R j
  config : ∀ i, Configuration G (off e τ) (R i) (fun j ↦ {a (τ i) j})

def RealizeRooms : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V] {n : ℕ}
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (τ : Fin n → C) (W : Set V) (R : Fin n → Set V), Network G cog e a →
    Rooms G e a τ W R → Exhibits (model G cog) e univ n

def MakeRooms : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V] {s d m n : ℕ}
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (q : Fin s → C) (π : Fin s → Equiv.Perm (Fin 3)) (l : Fin m → V)
    (W : Set V) (K : Fin s → Fin 3 → Set V) (f : Fin s → Fin 3 → ℕ)
    (r : Fin n → Fin 3 → Fin s) (Z : Fin n → Fin 3 → Set ℕ),
    Network G cog e a → Fan G e a s d m q π l W K f → Zones f d m n r Z →
      ∃ R, Rooms G e a (fun i ↦ q (r i 1)) W R

end GroupOptimization.GeneralDeltaIP.Mark
