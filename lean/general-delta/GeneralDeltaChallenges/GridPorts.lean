import GeneralDeltaChallenges.GridCode

/-! # Local data needed for the final binary projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {k : ℕ}

abbrev Ends (k : ℕ) := Fin k ⊕ Fin k

def edge (v : Ends k) (t : Fin k) : Board k := Sum.elim (fun i ↦ (i,t)) (fun j ↦ (t,j)) v

/-- Disjoint circuits indexed by vertices and by edges. Each incidence
label reads the sum of one allowed bit on each incident circuit. -/
structure Ports (U : Space E) (common : Bool) (C : Ends k → Set E) (D : Board k → Set E)
    (K : Ends k → Set E) (L : Board k → Set E) (p : Ends k → Fin k → E)
    (r : Board k → E) (e : Ends k → Fin k → E) : Prop where
  inj : Injective (Sum.elim C D)
  dir : Direct U (Set.range (Sum.elim C D))
  left : ∀ v t, p v t ∈ C v
  right : ∀ z, r z ∈ D z
  mode : ∀ v x, Allows (C v) (K v) x → Mode common (x ∘ p v)
  read : ∀ v t, ∀ x ∈ U, Allows (C v) (K v) x → Allows (D (edge v t)) (L (edge v t)) x →
    x (e v t) = x (p v t) + x (r (edge v t))
  realize : ∀ v y, Mode common y → ∃ x : Bits E, Allows (C v) (K v) x ∧ ∀ t, x (p v t) = y t
  free : ∀ z (b : ZMod 2), ∃ x : Bits E, Allows (D z) (L z) x ∧ x (r z) = b

def PortSelection : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ b : ℕ, 1 ≤ b ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (A B : Set (Set E)),
      Bipartite U A B → A.ncard = 2 * (2*k) → B.ncard = b →
      ∃ (common : Bool) (C : Ends k → Set E), ∃ D K L p r e, Ports U common C D K L p r e

def PortProjection : Prop :=
  ∀ {E : Type} [Fintype E] {k : ℕ} (U : Space E) (common : Bool) (C : Ends k → Set E)
    D K L p r e, Ports U common C D K L p r e → ∃ J : Set E, HasCode (center U J) k common

end GroupOptimization.GeneralDeltaIP.Grid
