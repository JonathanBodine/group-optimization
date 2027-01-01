import GeneralDeltaChallenges.RepairFinish

/-! # Sharp quantitative readout lemmas in Appendix B -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins

open Binary Relations PairRepair Block Module
open scoped Classical

def pairs (k : ℕ) := k * (k+1) / 2

/-- B.7. H and D split the pins on the K and J sides, respectively. -/
def Exchange : Prop :=
  FreePins ∧
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (k : ℕ) (H D : Set I),
    FewPins U O K k H D →
    let W := center U H
    let Y := center W D
    (∀ v : D → Bits I, (∀ d, release W D d.val (v d)) →
      let Z := Submodule.span (ZMod 2) (Set.range v)
      Y ⊔ Z = W ∧ Disjoint Y Z ∧ finrank (ZMod 2) W = k + D.ncard) ∧
    ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      ∃ Q : Space K, project Y K ≤ Q ∧ finrank (ZMod 2) Q ≤ pairs k ∧
        ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
          restrictCoords (ZMod 2) K x ∈ Q ∧
          ∀ y : Fin 3 → Bits I, (∀ i, y i ∈ Y ∧ ∀ j ∈ B i, x j = y i j) →
            ∀ e ∈ K, x e = y 0 e * y 1 e + y 1 e * y 2 e + y 2 e * y 0 e

/-- B.H, for every maximum selection and its two predictions. -/
def Predictions : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (T : Set J)
    (C : Set I) (R : Set J) (A B : Set I), Twin f T C R A B →
    (∀ R' A' B', Twin f T C R' A' B' → R'.ncard ≤ R.ncard) →
    ∀ j ∈ T \ R, ∀ y ∈ rows f R, ∀ z ∈ rows f R,
      (∀ i ∈ A, f j i = y i) → (∀ i ∈ B, f j i = z i) →
      size (C \ (A ∪ B)) (f j - y) ≤ 1 ∨ size (C \ (A ∪ B)) (f j - z) ≤ 1

def limitLong (n : ℕ) := (4*n+2)*(4*n+pairs n+4)^(n-1)

def limitBlocks (n : ℕ) := 4*(n+1)+pairs (n+1)+3

def limitClean (n : ℕ) := n + 2^(2*n+1)*(4*(n+1)+2^(n+1)*limitBlocks n)

/-- B.8. The layer parameter n may be any positive upper bound. -/
def Long : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Relations.Rel E M) (n : ℕ), 1 ≤ n →
    EvenMarks U → Limit U (output E M) n →
    ∀ x, Pair.Elementary U x → limitLong n < size (output E M) x →
      ∃ V ≤ U, ∃ s, 0 < s ∧ s ≤ n ∧ finrank (ZMod 2) U = finrank (ZMod 2) V + s ∧
        Limit V (output E M) (n-s)

/-- B.9. A clean section of dimension above the explicit threshold. -/
def LargeClean : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Relations.Rel E M) (n : ℕ), 1 ≤ n →
    EvenMarks U → Limit U (output E M) n →
    ∀ V, Section U V → Clean V → limitClean n < finrank (ZMod 2) V →
      ∃ W, U ≤ W ∧ EvenMarks W ∧ finrank (ZMod 2) W = finrank (ZMod 2) U + 1 ∧
        Limit W (output E M) (n-1)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins
