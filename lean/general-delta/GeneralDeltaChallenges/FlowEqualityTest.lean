import GeneralDeltaChallenges.FlowEqualityWick

/-! # Balanced tests of alternating response forms -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

variable {K V J : Type} [Field K]

def Test (side : V → Bool) (L : List V) :=
  (L.filter side).length = (L.filter (fun x ↦ !(side x))).length

def Free (B : J → V → V → K) (L : List V) (x : V) :=
  ∀ i, ∀ y ∈ L, B i y x = 0

/-- A character relation gives one nontrivial index indistinguishable
from the distinguished index by all balanced free pairs and quadruples. -/
def WickTest : Prop :=
  ∀ {K V J : Type} [Field K] [Fintype J] (side : V → Bool) (B : J → V → V → K)
    (w : J → K) (e : J), w e ≠ 0 →
    (∀ L, Test side L → L.length ≤ 4*(Fintype.card J - 1) → ∑ i, w i * pf (B i) L = 0) →
    ∃ (i : J) (L : List V), i ≠ e ∧ L.length ≤ 4*(Fintype.card J - 1) ∧
      ∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, Free B L x) →
        pf (B e) M = pf (B i) M

/-- The two diagonal blocks of a failed test agree up to reciprocal factors
if both are visible on the surviving free directions. -/
def WickRatio : Prop :=
  ∀ {K V : Type} [Field K] (side : V → Bool) (a b : V → V → K) (P : V → Prop),
    (∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, P x) → pf a M = pf b M) →
    (∀ d, ∃ x y, P x ∧ P y ∧ side x = d ∧ side y = d ∧ a x y ≠ 0) →
    ∃ s : K, s ≠ 0 ∧ ∀ x y, P x → P y →
      a x y = (if side x = side y then (if side x then s else s⁻¹) else 1) * b x y

end GroupOptimization.GeneralDeltaIP.Flow.Wick
