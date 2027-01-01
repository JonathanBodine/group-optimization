import GeneralDeltaChallenges.Paper3Repair
import GeneralDeltaChallenges.RelationGroups

/-! # Displays and readouts, §6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Readout

open Binary Relations PairRepair Module Function Block Replication
open scoped Classical

variable {E I M N : Type}

def PairBound (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) :=
  ∀ x, Pair.Elementary U x → wt (f x) ≤ 2

def product (S : Relations.Rel E M) (T : Relations.Rel I N) : Relations.Rel (E ⊕ I) (M ⊕ N) :=
  S.comap (read (ZMod 2) (Sum.map Sum.inl Sum.inl)) ⊓
  T.comap (read (ZMod 2) (Sum.map Sum.inr Sum.inr))

def change (E : Type) (h : Bits M →ₗ[ZMod 2] Bits N) :
    Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ N) :=
  LinearMap.pi (Sum.elim (fun e ↦ LinearMap.proj (.inl e))
    (fun i ↦ (LinearMap.proj i).comp (h.comp (marks E M))))

/-- Merge outputs by any partition. Pinning a merged pair to zero
equates the two old bits. Restriction to the complement drops them. -/
def Operations : Prop :=
  PinMarks ∧
  ∀ {E I M N : Type} [Fintype E] [Fintype I] [Fintype M] [Fintype N]
    (S : Relations.Rel E M), PairGen S →
    (∀ T : Relations.Rel I N, PairGen T → PairGen (product S T)) ∧
    (∀ g : M → N, PairGen (S.map (change E (collapse g))) ∧
      ∀ D : Set N, PairGen ((center (S.map (change E (collapse g))) (Sum.inr '' D)).map
        (change E (read (ZMod 2) (Subtype.val : ↥Dᶜ → N))))) ∧
    ∀ i : N → M, Injective i → PairGen (S.map (change E (read (ZMod 2) i)))

def Calculus : Prop :=
  Operations ∧ ∀ {E M : Type} [Fintype E] [Fintype M]
    (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    (PairBound U f ↔ PairGen (display U f)) ∧
    ∀ R b, PairGen R → distance (display U f) R ≤ b →
      ∃ (V : Space E) (g : Bits E →ₗ[ZMod 2] Bits M), PairBound V g ∧ distance U V ≤ b ∧
        distance (U ⊓ LinearMap.ker f) (V ⊓ LinearMap.ker g) ≤ b

/-- The graph and hence the map on the repaired domain are chosen
before the arbitrary extension of the original map. -/
def GraphicReadout : Prop :=
  ThreeCharts ∧ MatrixTables ∧ TableBound ∧
  ∃ h₀ : ℕ → ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] (S : Relations.Rel E M) (k : ℕ),
    (EvenMarks S → Limit S (output E M) k → repair S (h₀ k)) ∧
    (PairRepair.pinned S k → repair S (h₀ (3*k))) ∧
    (Faithful S → tableCost S k →
      let h := 2*h₀ (3*k)
      ∃ Q, Faithful Q ∧ PairGen Q ∧ EvenMarks Q ∧ distance S Q ≤ h ∧
        distance (domain S) (domain Q) ≤ h ∧ distance (vanishing S) (vanishing Q) ≤ h ∧
        ∀ f, S = display (domain S) f → ∃ g, Q = display (domain Q) g ∧
          PairBound (domain Q) g ∧ finrank (ZMod 2) (LinearMap.range (f-g)) ≤ h)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Readout
