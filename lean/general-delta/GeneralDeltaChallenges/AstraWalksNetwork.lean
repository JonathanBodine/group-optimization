import GeneralDeltaChallenges.FlowEqualityGuard

/-! # Appendix I. Blocking unit arcs in all small minimal cuts -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Network
open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E]

structure Net (V E : Type) where
  root : V
  tail : E → V
  head : E → V
  unit : Finset E

inductive Access (D : Net V E) (O : Finset E) : V → Prop where
  | start : Access D O D.root
  | step {e} : Access D O (D.tail e) → e ∉ O → Access D O (D.head e)

def boundary (D : Net V E) (R : Finset V) :=
  univ.filter fun e ↦ D.tail e ∈ R ∧ D.head e ∉ R

def Side (D : Net V E) (T R : Finset V) :=
  D.root ∈ R ∧ Disjoint R T ∧ boundary D R ⊆ D.unit

def Lower (D : Net V E) (T : Finset V) (k : ℕ) :=
  ∀ R, Side D T R → k ≤ (boundary D R).card

def cuts (D : Net V E) (T : Finset V) (O : Finset E) :=
  O ⊆ D.unit ∧ ∀ v ∈ T, ¬ Access D O v

def minimal (D : Net V E) (T : Finset V) (O : Finset E) :=
  cuts D T O ∧ ∀ e ∈ O, ¬ cuts D T (O.erase e)

def charge (b n : ℕ) := ∑ j ∈ range n, b^(j+1)

/-- For any lower bound on the minimum cut. This includes k=b+1
when the minimum capacity is infinite. -/
def Blocking : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (D : Net V E) (T : Finset V)
    (b k : ℕ), Lower D T k →
    ∃ O ⊆ D.unit, O.card ≤ charge b (b+1-k) ∧
      ∀ Z, minimal D T Z → Z.card ≤ b → ∀ e ∈ Z, e ∈ O ∨ ¬ Access D O (D.tail e)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Network
