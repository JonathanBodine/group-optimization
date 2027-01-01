import GeneralDeltaChallenges.Paper3Cells
import GeneralDeltaChallenges.Paper3Compression
import GeneralDeltaChallenges.SparseRepair
import GeneralDeltaChallenges.Glue

/-!
# Proposition 3.7. Attachment to overlapping interfaces

Each interface is an enumerated subset of the old ground set. The
dependent sum of the new label sets ensures disjointness of the new
coordinates even when several interfaces share old labels.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Replication

variable {E I : Type} (m : I → ℕ) (a : ∀ i, Fin (m i) → E) (B : I → Type)
  (V : ∀ i, Space (Fin (m i) ⊕ B i))

def parityConstraints (U : Space E) : Prop :=
  ∀ i, ∀ x ∈ U, ∑ j, x (a i j) = 0

def evenInterface {n : ℕ} {X : Type} (W : Space (Fin n ⊕ X)) : Prop :=
  ∀ z : Bits (Fin n), (∃ x ∈ W, ∀ j, x (.inl j) = z j) ↔ ∑ j, z j = 0

def labels (i : I) : (Fin (m i) ⊕ B i) → (E ⊕ Σ i, B i) :=
  Sum.elim (Sum.inl ∘ a i) (fun b ↦ .inr ⟨i, b⟩)

def pieces (J : Set I) : Space (E ⊕ Σ i, B i) :=
  ⨅ i ∈ J, (V i).comap (read (ZMod 2) (labels m a B i))

def attached (J : Set I) (U : Space E) : Space (E ⊕ Σ i, B i) :=
  pieces m a B V J ⊓ U.comap (read (ZMod 2) Sum.inl)

/-- Proposition 3.7(1). -/
def Attachment : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E)
    (m : I → ℕ) (a : ∀ i, Fin (m i) → E)
    (B : I → Type) [∀ i, Fintype (B i)] (V : ∀ i, Space (Fin (m i) ⊕ B i)),
    (∀ i, m i ≤ 3) → (∀ i, Function.Injective (a i)) → parityConstraints m a U →
    (∀ i, Regular (V i)) → (∀ i, evenInterface (V i)) →
    regularDistance U ≤ regularDistance (attached m a B V Set.univ U) ∧
    regularDistance (attached m a B V Set.univ U) ≤ 3 * regularDistance U

/-- Proposition 3.7, all three parts. -/
def StructuralReductions : Prop := Attachment ∧ InternalCells ∧ CompressionStability

end GroupOptimization.GeneralDeltaIP.Paper.S3
