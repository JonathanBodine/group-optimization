import GeneralDeltaChallenges.RepairMatch
import GeneralDeltaChallenges.RepairDisplay

/-! # Matching vertex coefficients on an interface -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def coeff [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E) :=
  center (dual T) (Sum.inl '' Sᶜ)

def translation (T : Relations.Rel E M) :=
  Sum.elim (0 : Bits E) (1 : Bits M) ∈ T

def freeInput (T : Relations.Rel E M) := T.map (marks E M) = ⊤

def CoeffBasics : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E),
    Pair.Supported (domain (coeff T S)) S ∧
      (translation T → EvenMarks (coeff T S)) ∧ (freeInput T → Faithful (coeff T S))

def MatchSum : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M),
    matching T R = vanishing (T ⊔ R)

def VanishDual : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
    dual (vanishing T) = domain (dual T)

def DualMatch : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (S : Set E),
    Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ →
    dual (matching T R) = matching (coeff T S) (coeff R Sᶜ)

def GapMatch : Prop :=
  ∀ {E M J : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M)
    (p : Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ J)) (d : Bits M →ₗ[ZMod 2] Bits J),
    (∀ x, phys E J (p x) = phys E M x) → (∀ x, marks E J (p x) = d (marks E M x)) →
    (∀ x, d x = 0 → ∃ c : ZMod 2, ∀ i, x i = c) →
    translation T → matching (T.map p) (R.map p) = matching T R

end GroupOptimization.GeneralDeltaIP.PairRepair
