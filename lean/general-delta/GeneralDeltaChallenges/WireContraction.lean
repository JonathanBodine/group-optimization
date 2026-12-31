import GeneralDeltaChallenges.Wiring
import GeneralDeltaChallenges.MirrorContraction

/-!
# Contracting the measurements pinned to zero

The new vertices are the connected classes of the pinned edges in
the literal graph. A class meeting its reverse becomes a ground point.
Several such ground points are permitted.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix
open scoped Classical

namespace Wiring

variable {V U : Type} {N : ℕ} (D : Wiring V N) (F : Finset (Fin N))
  (E : Wiring U F.card) (π : V → U)

structure QuotientMap : Prop where
  onto : Function.Surjective π
  base : π D.base = E.base
  rev : ∀ x, π (D.rev x) = E.rev (π x)
  src : ∀ i, π (D.src (F.orderEmbOfFin rfl i)) = E.src i
  dst : ∀ i, π (D.dst (F.orderEmbOfFin rfl i)) = E.dst i
  pin : ∀ i, i ∉ F → π (D.src i) = π (D.dst i)
  factor : ∀ p, D.Odd p → On F (D.read p) → ∃ z, E.Odd z ∧ p = z ∘ π

def keep (B : Finset (Fin N)) : Finset (Fin F.card) :=
  univ.filter fun i ↦ F.orderEmbOfFin rfl i ∈ B

end Wiring

def WireQuotient : Prop :=
  ∀ {V : Type} [Fintype V] {N : ℕ} (D : Wiring V N) (F : Finset (Fin N)),
    ∃ (U : Type) (_ : Fintype U) (E : Wiring U F.card) (π : V → U),
      D.QuotientMap F E π ∧ D.graph.Contraction E.graph π

def WireGround : Prop :=
  ∀ {V U : Type} {N A : ℕ} (D : Wiring V N) (F : Finset (Fin N))
    (E : Wiring U F.card) (π : V → U), D.QuotientMap F E π → D.Grounded A → E.Grounded A

def WireRestriction : Prop :=
  ∀ {V U : Type} {N h : ℕ} (D : Wiring V N) (F : Finset (Fin N))
    (E : Wiring U F.card) (π : V → U), D.QuotientMap F E π →
    ∀ T : Matrix (Fin h) (Fin N) ℤ, ∀ B : Finset (Fin N),
      D.Represents T B → E.Represents (restrictCols F T) (Wiring.keep F B)

def ShortPins : Prop :=
  ∀ {V : Type} [Fintype V] {N K : ℕ} (D : Wiring V N), D.graph.Short univ K →
    ∃ S : Finset (Fin N), S.card ≤ K ∧ ∀ {U : Type} (F : Finset (Fin N))
      (E : Wiring U F.card) (π : V → U), D.QuotientMap F E π → Disjoint S F →
      ∀ q, D.graph.Pack univ (q+1) → D.graph.Pack (E.graph.survives π) q

end GroupOptimization.GeneralDeltaIP.Gain
