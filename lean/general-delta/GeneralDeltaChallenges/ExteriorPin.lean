import GeneralDeltaChallenges.ExteriorGroup
import GeneralDeltaChallenges.ExteriorVertex

/-! # Gap pinning and boundary specialization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def pinRead (u : N → M) (T : Relations.Rel E M) :=
  gaps (center T (Sum.inr '' (Set.range u)ᶜ)) (Replication.read (ZMod 2) u)

def PinReadRepair : Prop :=
  ∀ {E M N : Type} [Fintype E] [Fintype M] [Fintype N] [Nonempty N]
    (u : N → M) (T : Relations.Rel E M) (k : ℕ),
    Injective u → repair T k → repair (pinRead u T) k

def Integrate : Prop :=
  ∀ {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)),
    groups u p → ∀ x : Bits (Fin (n+1)), (∀ i ∉ Set.range u, cyclic n x i = 0) →
    ∃ y, Replication.read (ZMod 2) p y = x

def RestrictGaps : Prop :=
  ∀ {E : Type} {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1))
    (T : Relations.Rel E (Fin (n+1))), groups u p →
    gaps (restrictTo p T) (cyclic m) = pinRead u (gaps T (cyclic n))

def within [Fintype E] (T : Relations.Rel E (Fin (n+1))) (k : ℕ) :=
  repair (dual T) k ∨ repair (gaps T (cyclic n)) k

def RestrictBoth : Prop :=
  ∀ {E : Type} [Fintype E] {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1))
    (p : Fin (n+1) → Fin (m+1)) (T : Relations.Rel E (Fin (n+1))) (k : ℕ),
    groups u p → within T k → within (restrictTo p T) k

end GroupOptimization.GeneralDeltaIP.Exterior
