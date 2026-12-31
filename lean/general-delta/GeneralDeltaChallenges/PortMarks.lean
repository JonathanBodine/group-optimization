import GeneralDeltaChallenges.PortNormalize
import GeneralDeltaChallenges.Glue

/-! # Three binary marker coordinates on a wing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

variable {E : Type} {r : ℕ} {Q P : Submodule ℚ (E → ℚ)}

abbrev Triple := Fin 3 → Bin

def even (v : Triple) := v 2 = v 0 + v 1

structure Marks (U V : Space E) (W : Space (E ⊕ Fin 3)) : Prop where
  reg : Regular W
  sum : ∀ w ∈ W, even (w ∘ Sum.inr)
  all : ∀ z, z ∈ V ↔ ∃ t : Triple, Sum.elim z t ∈ W
  fiber : ∀ z, z ∈ U ↔ Sum.elim z 0 ∈ W

def tagged (U V : Space E) := ∃ W, Marks U V W

def adapt (a b : Triple) : Space (Fin 3 ⊕ Fin 3) :=
  Submodule.span Bin {Sum.elim a ![1,0,1],Sum.elim b ![0,1,1]}

def Adapter : Prop :=
  ∀ a b : Triple, Regular (adapt a b) ∧
    ∀ w, w ∈ adapt a b ↔ even (w ∘ Sum.inr) ∧
      w ∘ Sum.inl = w (.inr 0) • a + w (.inr 1) • b

def Join : Prop :=
  ∀ {E F : Type} [Fintype E] [Fintype F] (U : Space E) (V : Space F)
    (a : Fin 3 → E) (b : Fin 3 → F), Regular U → Regular V →
    (∀ x ∈ U, even (x ∘ a)) → (∀ x ∈ V, even (x ∘ b)) →
    Regular (matching U V a b)

def Plug : Prop :=
  ∀ {E : Type} [Fintype E] (W : Space (E ⊕ Fin 3)) (a b : Triple),
    Regular W → (∀ w ∈ W, even (w ∘ Sum.inr)) → even a → even b →
    ∃ Z : Space (E ⊕ Fin 3), Regular Z ∧ ∀ z,
      z ∈ Z ↔ even (z ∘ Sum.inr) ∧
        Sum.elim (z ∘ Sum.inl) (z (.inr 0) • a + z (.inr 1) • b) ∈ W

def Describe : Prop :=
  ∀ {E : Type} {r : ℕ} (A : Table E r Bin) (w : E ⊕ Fin 3 → Bin),
    w ∈ Submodule.span Bin (Set.range A.extended.row) ↔ even (w ∘ Sum.inr) ∧
      w ∘ Sum.inl - (w (.inr 0) • A.a + w (.inr 1) • A.b) ∈
        Submodule.span Bin (Set.range A.T.row)

def Supported : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r Bin) (U V : Space E),
    A.spans U V → tagged U V → supported A

end GroupOptimization.GeneralDeltaIP.PortChart
