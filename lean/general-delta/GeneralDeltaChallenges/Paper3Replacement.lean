import GeneralDeltaChallenges.Shore
import GeneralDeltaChallenges.Separation

/-! # Statements for exact replacement and cut concentration in §3.2 -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Saturation Cap Minimum Replication Separation

/-- Lemma 3.4(1). -/
def LocalComparison : Prop :=
  ∀ {E : Type} [Fintype E] (X R : Submodule (ZMod 2) (E → ZMod 2)) (A : Set E),
    Regular (sectionSpace X A) → Regular (project X A) →
    Regular R → codimSum X R = regularCost X →
    codimSum (sectionSpace X A) (sectionSpace R A) ≤ 2 * cutOrder X A ∧
    codimSum (project X A) (project R A) ≤ 2 * cutOrder X A ∧
    cutOrder R A ≤ 5 * cutOrder X A

/-- Lemma 3.4(2). The right coordinates keep their labels. The old
hypothesis on the cap of the left section is absent. -/
def FiniteReplacement : Prop :=
  ∀ D b : ℕ, 1 ≤ D → ∃ n : ℕ,
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (A : Set E)
      [Fintype A] [Fintype ↥(Aᶜ : Set E)],
      rho L ≤ D → cutOrder L A = cutOrder (modTwo L) A → cutOrder L A ≤ b →
      Regular (sectionSpace (modTwo L) A) → Regular (project (modTwo L) A) →
      ∃ (X : Type) (_ : Fintype X) (M : Submodule ℚ (X ⊕ ↥(Aᶜ : Set E) → ℚ)),
        Nat.card X ≤ n ∧ rho M = rho L ∧ regularCost (modTwo M) = regularCost (modTwo L) ∧
        cutOrder M (Set.range Sum.inl) = cutOrder L A ∧
        cutOrder (modTwo M) (Set.range Sum.inl) = cutOrder (modTwo L) A ∧
        copies M Sum.inr = project L Aᶜ ∧ right M = sectionSpace L Aᶜ ∧
        copies (modTwo M) Sum.inr = project (modTwo L) Aᶜ ∧
        right (modTwo M) = sectionSpace (modTwo L) Aᶜ ∧
        Regular (copies (modTwo M) Sum.inl) ∧ Regular (left (modTwo M))

/-- Lemma 3.4, with a uniform replacement size depending only on D and b. -/
def ComparisonReplacement : Prop := LocalComparison ∧ FiniteReplacement

/-- The shore of size at most n is the one with both caps one. -/
def SmallShore {E : Type} (D n : ℕ) (L : Submodule ℚ (E → ℚ)) (A B : Set E)
    [Fintype A] [Fintype B] : Prop :=
  Nat.card A ≤ n ∧ rho (project L A) = 1 ∧ rho (sectionSpace L A) = 1 ∧
    Regular (project (modTwo L) A) ∧ Regular (sectionSpace (modTwo L) A) ∧
    rho (project L B) = D ∧ rho (sectionSpace L B) = D

/-- Corollary 3.5. A uniform assertion for *every* minimum-size witness
above the threshold. Only boundedness at smaller caps is needed. -/
def Concentration : Prop :=
  ∀ D : ℕ, 2 ≤ D →
    (∃ a : ℕ, ∀ {I : Type} [Fintype I] (U : Submodule ℚ (I → ℚ)),
      rho U < D → regularCost (modTwo U) ≤ a) →
    ∃ g : ℕ → ℕ, Monotone g ∧ (∀ b, 0 < g b) ∧
    ∀ b, ∃ N : ℕ, ∀ j, N ≤ j →
      ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)), Minimal D j L →
      ∀ A : Set E, ∀ [Fintype A] [Fintype ↥(Aᶜ : Set E)],
        min (cutOrder L A) (cutOrder (modTwo L) A) ≤ b →
        cutOrder L A = cutOrder (modTwo L) A ∧
          (SmallShore D (g b) L A Aᶜ ∨ SmallShore D (g b) L Aᶜ A)

end GroupOptimization.GeneralDeltaIP.Paper.S3
