import GeneralDeltaChallenges.ExteriorInspect
import GeneralDeltaChallenges.ExteriorRepeat

/-! # Bounded artificial inputs and observations at a disk -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

open CyclicTest

def diskTests [Fintype E] (T : Relations.Rel E (Fin (n+1))) (s w e : ℕ) :=
  ∀ D, chart (domain (dual T)) D →
    ∀ {J : Type} [Fintype J] (q : J → E), Injective q → Set.range q ⊆ D →
    Fintype.card J ≤ s →
    ∀ {m : ℕ} (u : Fin (m+1) ↪o Fin (n+1)), m ≤ w →
    ∀ p, groups u p → within (observe (restrictTo p T) D q) e

def DiskSample : Prop :=
  ∀ e : ℕ, ∃ b w : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))),
    (∀ {L : Type} [Fintype L] (q : L → J), Injective q → Fintype.card L ≤ 2^(w+1) →
      ∀ {m : ℕ} (u : Fin (m+1) ↪o Fin (n+1)), m ≤ w → within (rim (select (f ∘ q) u)) e) →
    good f b

def DiskBasis : Prop :=
  ∀ {E : Type} [Fintype E] {n : ℕ} (W : Space E)
    (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))) (D : Set E) (v : E → Bits E) (k : ℕ),
    IdentityRows W D v → good (fun i : D ↦ H (v i.val)) k →
    low W ((derivative n).comp H) D k ∨ forest W H D k

def DiskTables : Prop :=
  ∀ e : ℕ, ∃ b w : ℕ, ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
    translation T → freeInput T → diskTests T (2^(w+1)) w e → cyclicTest T b

def DiskBound : Prop :=
  ∀ e : ℕ, ∃ b w : ℕ, ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
    translation T → freeInput T → diskTests T (2^(w+1)) w e → within T b

end GroupOptimization.GeneralDeltaIP.Exterior
