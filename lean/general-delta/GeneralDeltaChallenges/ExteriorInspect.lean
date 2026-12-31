import GeneralDeltaChallenges.ExteriorCommute
import GeneralDeltaChallenges.ExteriorCost

/-! # Reading specialized tables on selected observations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

open CyclicTest

def RestrictTable : Prop :=
  ∀ {M N J : Type} [Fintype M] [Fintype N] [Fintype J] (f : J → Bits M) (p : M → N),
    restrictTo p (table f) = table (push p ∘ f)

def RestrictRim : Prop :=
  ∀ {J : Type} [Fintype J] {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1))
    (p : Fin (n+1) → Fin (m+1)) (f : J → Bits (Fin (n+1))),
    groups u p → restrictTo p (rim f) = rim (select f u)

def InspectRim : Prop :=
  ∀ {E J : Type} [Fintype E] [Fintype J] {m n : ℕ} (T : Relations.Rel E (Fin (n+1)))
    (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))) (D : Set E)
    (v : E → Bits E) (q : J → E) (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)),
    Coordinates T W H (cyclic n) (derivative n) → IdentityRows W D v →
    Set.range q ⊆ D → groups u p →
    observe (restrictTo p T) D q = rim (select (H ∘ v ∘ q) u)

def InspectLevel : Prop :=
  ∀ {E J M N : Type} [Fintype E] [Fintype J] [Fintype M] [Fintype N]
    (T : Relations.Rel E M) (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M)
    (D : Set E) (v : E → Bits E) (q : J → E) (p : M → N),
    dual T = display W H → IdentityRows W D v → Set.range q ⊆ D →
    observe (restrictTo p T) D q = table (push p ∘ H ∘ v ∘ q)

end GroupOptimization.GeneralDeltaIP.Exterior
