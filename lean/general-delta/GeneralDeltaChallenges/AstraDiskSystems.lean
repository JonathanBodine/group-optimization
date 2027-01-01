import GeneralDeltaChallenges.SignalEnds

/-! # Layered systems, protocols and grid partitions (D.30, D.31, D.36) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Border Timed Signal
open scoped Classical

variable {R C S T : Type} {n m : ℕ} [Fintype R] [Fintype C] [Fintype T]
    {P : Data R C S T} {Z : Set (R × Fin m)} {J : Set (C × Fin (m+1))}
    {p : Offset R T} {x : Bits R} {z : Bits T} {φ ψ : Fin (m+1) → Bits R}

/-- The increment (i,k) goes from level k to level k+1. -/
def partialSum (ξ : Bits (R × Fin m)) (l : Fin (m+1)) : Bits R :=
  fun i ↦ ∑ k : Fin m, if k.val < l.val then ξ (i,k) else 0

def totals (ξ : Bits (R × Fin m)) := partialSum ξ (Fin.last _)

def system (P : Data R C S T) (Z : Set (R × Fin m)) (J : Set (C × Fin (m+1)))
    (z : Bits T) (ξ : Bits (R × Fin m)) :=
  (∀ e ∈ Z, ξ e = 0) ∧ ∀ j ∈ J,
    evaluate P.base (totals ξ) j.1 + (z ⬝ᵥ P.feed j.1) +
      evaluate P.jump (partialSum ξ j.2) j.1 = 0

/-- D.30, with the equation count relaxed to an upper bound. -/
def ForbiddenSystems : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype T] (P : Data R C S T),
    admissible P → ∀ m : ℕ, ∀ Z : Set (R × Fin m), ∀ J : Set (C × Fin (m+1)),
      Z.ncard + J.ncard ≤ Fintype.card R * m → J.Nonempty →
      (∀ z, ∃! ξ, system P Z J z ξ) →
      ∃ z ξ, system P Z J z ξ ∧ evaluate P.out (totals ξ) ≠ 0

def layerRules (P : Data R C S T) (p : Offset R T)
    (Z : Set (R × Fin m)) (J : Set (C × Fin (m+1))) (x : Bits R) (z : Bits T)
    (φ : Fin (m+1) → Bits R) :=
  φ 0 = p x z ∧ φ (Fin.last _) = p x z + x ∧
    (∀ i l, (i,l) ∈ Z → φ l.castSucc i = φ l.succ i) ∧
    (∀ j ∈ J, value P p x z (φ j.2) j.1 = 0)

/-- Determination by the equations of a step. The copy equations are
symmetric across the boundary of the step. The readings are imposed at
its new level. -/
def determined (P : Data R C S T) (p : Offset R T)
    (Z : Set (R × Fin m)) (J : Set (C × Fin (m+1))) (k : Fin m) (l : Fin (m+1)) :=
  ∀ x z (a b : Bits R), (∀ i, (i,k) ∈ Z → a i = b i) →
    (∀ c, (c,l) ∈ J → value P p x z a c = 0) →
    (∀ c, (c,l) ∈ J → value P p x z b c = 0) → a = b

/-- D.31. A system satisfying the full step and test equations projects to
a solution of the substituted tests, and conversely. Only determinacy of
each step and the resulting bound on the total number of equations are used. -/
def ForbiddenProtocols : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype T] (P : Data R C S T),
    admissible P → ∀ (p : Offset R T) (m : ℕ) (cut : Fin m)
      (Z : Set (R × Fin m)) (J : Set (C × Fin (m+1))),
      Z.ncard + J.ncard ≤ Fintype.card R * m → J.Nonempty →
      (∀ k < cut, determined P p Z J k k.succ) →
      (∀ k > cut, determined P p Z J k k.castSucc) →
      ¬ ((∀ z, ∃! x, ∃ φ, layerRules P p Z J x z φ) ∧
        ∀ x z φ, layerRules P p Z J x z φ → evaluate P.out x = 0)


abbrev Cell (n m : ℕ) := Fin (n+1) × Fin (m+1)

def terminal (m : ℕ) (i : Label n) : Cell n m :=
  (i.1,if i.2 then Fin.last m else 0)

/-- Connectedness in the rectangular grid by the bit-color criterion. -/
def gridConnected (U : Set (Cell n m)) :=
  ∀ f : Cell n m → ZMod 2,
    (∀ (i : Fin n) k, (i.castSucc,k) ∈ U → (i.succ,k) ∈ U →
      f (i.castSucc,k) = f (i.succ,k)) →
    (∀ i (k : Fin m), (i,k.castSucc) ∈ U → (i,k.succ) ∈ U →
      f (i,k.castSucc) = f (i,k.succ)) →
    ∀ u ∈ U, ∀ v ∈ U, f u = f v

structure Realization (m : ℕ) (part : Label n → Fin (n+1))
    (B : Fin (n+1) → Set (Cell n m)) : Prop where
  disjoint : Pairwise fun i j ↦ Disjoint (B i) (B j)
  connected : ∀ i, gridConnected (B i)
  ends : ∀ i u, terminal m u ∈ B i ↔ part u = i

def compatible (part : Label n → Fin (n+1)) (f : Bits (Label n)) :=
  ∀ u v, part u = part v → f u = f v

/-- D.36. A surjective assignment of the terminal labels to as many
blocks as there are sites is non-through iff some vertical pair splits. -/
def ForbiddenPartitions : Prop :=
  ∀ {n m : ℕ} {S T : Type} [Fintype T] (P : Road n S T),
    path P → admissible P → 2 ≤ m →
    ∀ part : Label n → Fin (n+1), Function.Surjective part →
      (∃ i, part (i,false) ≠ part (i,true)) →
      ∀ B, Realization m part B →
      ¬ ((∀ z, ∃! x, compatible part (ends P x z)) ∧
        ∀ x z, compatible part (ends P x z) → evaluate P.out x = 0)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
