import GeneralDeltaChallenges.CliqueDisplay

/-! # Repair when the complete list spans -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

def cuts (a b : E → V) : Bits V →ₗ[ZMod 2] Bits E :=
  LinearMap.pi fun i ↦ (LinearMap.proj (a i) : Bits V →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (b i)

def Graphical (W : Space E) :=
  ∃ (V : Type) (_ : Fintype V) (a b : E → V), W = LinearMap.range (cuts a b)

def Determined (B : Relations.Rel E M) :=
  ∀ x ∈ B, marks E M x = 0 → x = 0

def AllPairs : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M] (B : Relations.Rel E M),
    Determined B → Sum.elim (0 : Bits E) (1 : Bits M) ∈ B → PairGen (dual B) →
    ∀ e, ∃ a b : M, ∀ x ∈ B, x (.inl e) = x (.inr a) + x (.inr b)

def FreeVertices : Prop :=
  ∀ {M : Type} [Fintype M] (V : Space M), 1 ∈ V → Generated (dual V) →
    ∃ p : M → M, V = Replication.copies ⊤ p

def ToGraph : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M] (B : Relations.Rel E M),
    Determined B → Sum.elim (0 : Bits E) (1 : Bits M) ∈ B → PairGen (dual B) →
    Graphical (B.map (phys E M))

def CompletePotentials : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E),
    CompleteAt U q → ∃ (B : Relations.Rel E (Fin n)) (a : Arc (Fin n) → E),
      Potentials U B a ∧ B.map (marks E (Fin n)) = ⊤ ∧ Determined B

def Singletons : Prop :=
  ∀ {E : Type} [Fintype E] (U W : Space E) (Q : Set E) (b : ℕ),
    W ≤ U → distance U W ≤ b → Graphical W → Display U Q b 1

def StartAt (D b : ℕ) :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E),
    WithCap D U → 1 ≤ n → CompleteAt U q → Display U (Set.range q) b 1

def Start : Prop := ∀ D, 2 ≤ D → ∃ b, StartAt D b

end GroupOptimization.GeneralDeltaIP.Clique
